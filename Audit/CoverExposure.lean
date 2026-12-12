import Audit.LossPayments

namespace Obligations.Audit.CoverExposure
open Consistency Composition Paragraphs SettlementPaths
open IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Cover
open GuaranteeCoverConsistency (Payment)
open GuaranteeLossConsistency (feasible)

/-- Одна выплата по гарантии. Поля returned отражают состоявшееся
возмещение банку, restored — уже полученное возмещение вреда.
Размер причинно связанной выплаты задан отдельно от её соответствия гарантии. -/
structure Facts where
  payment : Payment
  returnedPrincipal : Nat
  returnedSurety : Nat
  causal : Nat
  restoredBank : Nat
  restoredPrincipal : Nat
  established : Option Shares

def gross (p : Parts) := p.proper + p.byAgreement + p.byConsent
def assessed (p : Payment) := p.rules.performance p.paid p.conforms p.consent
def limit (p : Payment) := gross (assessed p)
def returned (h : Facts) := h.returnedPrincipal + h.returnedSurety
def pockets (h : Facts) : Shares :=
  ⟨h.payment.paid - returned h,h.returnedPrincipal,h.returnedSurety⟩
def restored (h : Facts) := h.restoredBank + h.restoredPrincipal
def room (h : Facts) (x : Shares) :=
  h.restoredBank ≤ x.bank ∧ h.restoredPrincipal ≤ x.principal

def Valid (h : Facts) :=
  returned h ≤ limit h.payment ∧ h.causal ≤ h.payment.paid ∧
  room h (pockets h) ∧ restored h ≤ h.causal ∧
  ∀ x, h.established = some x → feasible (pockets h) h.causal x ∧ room h x

def loss (h : Facts) : GuaranteeLossConsistency.History :=
  ⟨pockets h,h.causal,h.established⟩

def coverInput : Projection Facts Unit Payment Unit := ⟨Facts.payment,id⟩
def lossInput : Projection Facts Unit GuaranteeLossConsistency.History Unit := ⟨loss,id⟩

abbrev cover := (instanceAt ⟨.security,23⟩ PUnit.unit).model
abbrev allocation := (instanceAt ⟨.security,19⟩ PUnit.unit).model

def base := Composition.model cover allocation coverInput lossInput
  (fun a c x => room a.history x ∧
    (pockets a.history).bank = c.2 + (gross c.1 - returned a.history))

abbrev Result := (Parts × Nat) × Shares

def paid (a : Assessment Facts Unit) (d p : Nat) :=
  let clock : Date := ⟨(),a.cut,a.knownThrough,()⟩
  p ≤ d ∧ Witness PaymentConsistency.distribution (pay d clock p) (shares d p) ∧
    Witness PaymentDischargeConsistency.settlement (pay d clock p) (settled d p)

def payments (a : Assessment Facts Unit) (o : Result) :=
  paid a (gross o.1.1) (returned a.history) ∧
  paid a o.2.bank a.history.restoredBank ∧
  paid a o.2.principal a.history.restoredPrincipal

def model := {base with
  admissible := fun a => a.knownThrough.before a.cut = false ∧ Valid a.history
  possible := fun a o => base.possible a o ∧ payments a o}

variable (h : Facts)

theorem bound (p : Payment) : limit p ≤ p.paid := performanceWithinPayment ..

theorem total (ok : Valid h) : (pockets h).total = h.payment.paid := by
  have le := Nat.le_trans ok.1 (bound h.payment)
  simp only [pockets,Shares.total,returned] at le ⊢
  omega

theorem sufficient (ok : Valid h) :
    ∃ x, feasible (pockets h) h.causal x ∧ room h x ∧
      ∀ y, h.established = some y → y = x := by
  cases e : h.established with
  | some x => exact ⟨x,(ok.2.2.2.2 x e).1,(ok.2.2.2.2 x e).2,by simp⟩
  | none =>
    let b := min (pockets h).bank (h.causal - h.restoredPrincipal)
    let p := min (pockets h).principal (h.causal - b)
    have cap : h.causal ≤ (pockets h).total := by rw [total h ok]; exact ok.2.1
    have r := ok.2.2.1
    have l := ok.2.2.2.1
    refine ⟨⟨b,p,h.causal-b-p⟩,?_,?_,by simp⟩ <;>
      simp only [feasible,room,Shares.total,restored,p,b] at cap r l ⊢ <;> omega

variable (a : Assessment Facts Unit)

theorem post (clock : a.knownThrough.before a.cut = false) (d p : Nat) (le : p ≤ d) :
    paid a d p := by
  refine ⟨le,?_,SettlementPaths.final _ _ _ clock⟩
  have w := dist d p ⟨(),a.cut,a.knownThrough,()⟩ clock
  rw [Nat.min_eq_left le] at w
  exact w

theorem localValid (ok : model.admissible a) : base.admissible a := by
  refine ⟨trivial,?_,fun x e => (ok.2.2.2.2.2 x e).1⟩
  change a.history.causal ≤ (pockets a.history).total
  rw [total _ ok.2]
  exact ok.2.2.1

theorem coverExact (c : Parts × Nat) (w : Witness cover (coverInput a) c) :
    c.1 = assessed a.history.payment ∧ gross c.1 + c.2 = a.history.payment.paid :=
  ⟨(GuaranteeCoverConsistency.split_iff _ _).mp w.1.1,w.1.2⟩

def Supported (x : Shares) :=
  feasible (pockets a.history) a.history.causal x ∧ room a.history x ∧
  ∀ y, a.history.established = some y → y = x

theorem exact (ok : model.admissible a) (x : Shares) :
    (∃ c, Witness model a (c,x)) ↔ Supported a x := by
  constructor
  · rintro ⟨c,w⟩
    exact ⟨w.1.1.2.1.1,w.1.1.2.2.1,w.1.1.2.1.2⟩
  · rintro ⟨f,r,e⟩
    obtain ⟨c,w⟩ := GuaranteeCoverConsistency.cover_realizable (coverInput a) trivial
    obtain ⟨eq,sum⟩ := coverExact a c w
    have le : returned a.history ≤ gross c.1 := by rw [eq]; exact ok.2.1
    have bal : (pockets a.history).bank = c.2 + (gross c.1 - returned a.history) := by
      simp only [pockets]
      omega
    have l := GuaranteeLossConsistency.loss_witness (lossInput a) (localValid a ok).2 x ⟨f,e⟩
    have v : Witness base a (c,x) := (Composition.witness_iff ..).mpr ⟨w,l,r,bal⟩
    exact ⟨c,⟨v.1,post a ok.1 _ _ le,post a ok.1 _ _ r.1,post a ok.1 _ _ r.2⟩,v.2⟩

theorem joint : JointlyRealizable model := by
  intro b ok
  obtain ⟨x,g⟩ := sufficient _ ok.2
  obtain ⟨c,w⟩ := (exact b ok x).mpr g
  exact ⟨_,w⟩

theorem necessary (x : Result) (w : Witness model a x) : Valid a.history := by
  have v : Witness base a x := ⟨w.1.1,w.2⟩
  obtain ⟨c,l,r,_⟩ := (Composition.witness_iff ..).mp v
  obtain ⟨eq,_⟩ := coverExact a _ c
  have le : returned a.history ≤ limit a.history.payment := by
    have le := w.1.2.1.1
    rw [eq] at le
    exact le
  have bound' := Nat.le_trans le (bound _)
  have f : feasible (pockets a.history) a.history.causal x.2 := l.1.1
  refine ⟨le,?_,⟨Nat.le_trans r.1 f.2.1,Nat.le_trans r.2 f.2.2.1⟩,?_,?_⟩
  · simp only [feasible,pockets,Shares.total,returned] at f bound'
    omega
  · simp only [feasible,room,Shares.total,restored] at f r ⊢
    omega
  · intro y h
    rw [l.1.2 y h]
    exact ⟨f,r⟩

theorem conservation (x : Result) (w : Witness model a x) :
    let b := x.2.bank - a.history.restoredBank
    let p := x.2.principal - a.history.restoredPrincipal
    b + p + x.2.surety + restored a.history = a.history.causal ∧
    b + a.history.restoredBank ≤ x.1.2 + (gross x.1.1 - returned a.history) := by
  have f : feasible (pockets a.history) a.history.causal x.2 := w.1.1.2.1.1
  have r : room a.history x.2 := w.1.1.2.2.1
  have eq : (pockets a.history).bank = x.1.2 + (gross x.1.1 - returned a.history) := w.1.1.2.2.2
  simp only [feasible,room,Shares.total,restored] at f r ⊢
  omega

end Obligations.Audit.CoverExposure
