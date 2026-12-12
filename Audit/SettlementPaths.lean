import Audit.RegistrySearch

namespace Obligations.Audit.SettlementPaths
open Consistency Composition Paragraphs ParagraphFields LocalVariants RegistrySearch
open PaymentConsistency PaymentDischargeConsistency PaymentAllocation

/-- Реконструкция сверки денежного требования с назначенным платежом.
Основание долга и выбранная денежная проекция задаются до расчёта. -/
structure Basis where
  number : Paragraph
  args : (entry number).schema.Parameters
  facts : (instanceAt number args).History
  reading : (instanceAt number args).Reading
  value : (instanceAt number args).Outcome → Option Nat
  variableResult : fixed number = false

inductive Topic where | basis | distribution | discharge
  deriving DecidableEq
inductive Field where | opening | credited | closing | excess
  deriving DecidableEq

abbrev Ledger := Outcome Field (fun _ => Option Nat)
abbrev Line := Report Field (fun _ => Option Nat)
abbrev App := Use Unit Unit Field (fun _ => Option Nat)
abbrev Date := Assessment Unit Unit

variable (b : Basis) (debt cash : Nat) (a : Date)

def atCut : Assessment (instanceAt b.number b.args).History (instanceAt b.number b.args).Reading :=
  ⟨b.facts,a.cut,a.knownThrough,b.reading⟩
def openLine (v : Option Nat) : Line
  | .opening => some v
  | _ => none

def allocation (v : Amounts) : Line
  | .opening => some (some debt)
  | .credited => some (some v.first)
  | _ => none

def discharge (v : Account → Nat) : Line
  | .credited => some (some (cash - v .unapplied))
  | .closing => some (some (v (.debt .first)))
  | .excess => some (some (v .unapplied))
  | _ => none

def pay (n : Nat) : Assessment History Unit :=
  ⟨⟨⟨debt,0⟩,n,.only .first⟩,a.cut,a.knownThrough,()⟩

def uses : Topic → App
  | .basis => ⟨b.number,b.args,fun _ => True,atCut b,fun x => openLine (b.value x)⟩
  | .distribution => ⟨⟨.performance,14⟩,PUnit.unit,fun _ => True,
      fun t => pay debt t (min cash debt),allocation debt⟩
  | .discharge => ⟨⟨.termination,1⟩,PUnit.unit,fun _ => True,
      fun t => pay debt t cash,discharge cash⟩

instance (i : Topic) : Decidable ((uses b debt cash i).applies a) := by
  cases i <;> exact isTrue trivial

def Valid := a.knownThrough.before a.cut = false ∧
  (instanceAt b.number b.args).model.admissible (atCut b a)

private theorem paid_ok : History.feasible (pay debt a (min cash debt)).history :=
  ⟨by simp [pay,Amounts.total]; exact Nat.min_le_right ..,Nat.min_le_right ..⟩

theorem valid (ok : Valid b a) (i : Topic) : validUse (uses b debt cash i) a := by
  intro _
  cases i with
  | basis =>
    refine ⟨ok.2,?_⟩
    intro x y _ _ h
    have single : restricted b.number = false := by
      have f := b.variableResult
      simp [fixed] at f
      exact f.2
    change same b.number _ _ x y at h
    simp [same,single] at h
    rw [h]
  | distribution => exact ⟨⟨ok.1,paid_ok debt cash a⟩,
      fun x y _ _ (eq : x = y) => congrArg (allocation debt) eq⟩
  | discharge => exact ⟨⟨ok.1,paid_ok debt cash a⟩,
      fun x y _ _ (eq : x = y) => congrArg (discharge cash) eq⟩

def shares : Amounts := ⟨min cash debt,0⟩
def settled : Account → Nat
  | .debt .first => debt - min cash debt
  | .debt .second => 0
  | .unapplied => cash - min cash debt

private theorem forced (v : Amounts) (ok : Order.Allows (.only .first) ⟨debt,0⟩ (min cash debt) v) :
    v = shares debt cash :=
  Order.shares_unique _ _ _ _ _ ok ⟨Nat.min_le_right ..,Nat.le_refl _,Nat.add_zero _,rfl⟩

theorem dist (clock : a.knownThrough.before a.cut = false) :
    Witness distribution (pay debt a (min cash debt)) (shares debt cash) := by
  obtain ⟨v,w⟩ := distribution_realizable _ ⟨clock,paid_ok debt cash a⟩
  exact forced _ _ v w.1 ▸ w

theorem final (clock : a.knownThrough.before a.cut = false) :
    Witness settlement (pay debt a cash) (settled debt cash) := by
  obtain ⟨v,w⟩ := settlement_realizable (pay debt a cash) ⟨clock,paid_ok debt cash a⟩
  have eq : v = settled debt cash := by
    obtain ⟨x,h,rfl⟩ := w.1
    cases forced debt cash x h
    funext k
    cases k with
    | debt i => cases i <;> rfl
    | unapplied => rfl
  exact eq ▸ w

def seed (clock : a.knownThrough.before a.cut = false) :
    ∀ i, Evidence (uses b debt cash i) a
  | .basis => fun _ h => False.elim (by have eq : fixed b.number = true := h; rw [b.variableResult] at eq; contradiction)
  | .distribution => fun _ _ => ⟨shares debt cash,dist debt cash a clock⟩
  | .discharge => fun _ _ => ⟨settled debt cash,final debt cash a clock⟩

def ids := [Topic.basis,.distribution,.discharge]
def keys := [Field.opening,.credited,.closing,.excess]

def run (clock : a.knownThrough.before a.cut = false) :=
  check a (uses b debt cash) ids keys (seed b debt cash a clock)

def result : Ledger
  | .opening => some debt
  | .credited => some (min cash debt)
  | .closing => some (debt - min cash debt)
  | .excess => some (cash - min cash debt)

def Admits := ∃ x, Witness (instanceAt b.number b.args).model (atCut b a) x ∧ b.value x = some debt

theorem criterion (ok : Valid b a) :
    run b debt cash a ok.1 = true ↔ Admits b debt a := by
  have eq := PathSearch.verified (vertices ids) keys
    (fun i => menu (uses b debt cash i) a (seed b debt cash a ok.1 i))
    a (uses b debt cash) (result debt cash)
    (fun i => menu_exact _ _ _ (valid b debt cash a ok i)) ids
    (vertices_all ids (by intro i; cases i <;> decide)) (by intro k; cases k <;> decide)
    (by intro i; cases i <;> decide)
  unfold run check
  rw [eq]
  constructor
  · rintro ⟨o,w⟩
    obtain ⟨x,h,l⟩ := w .basis trivial
    obtain ⟨y,_,r⟩ := w .distribution trivial
    exact ⟨x,h,(l .opening _ rfl).symm.trans (r .opening _ rfl)⟩
  · rintro ⟨x,w,eq⟩
    refine ⟨result debt cash,?_⟩
    intro i _
    cases i with
    | basis =>
      refine ⟨x,w,?_⟩
      change extendsReport _ (openLine (b.value x))
      rw [eq]
      intro k v h
      cases k <;> first | contradiction | exact Option.some.inj h
    | distribution =>
      refine ⟨_,dist debt cash a ok.1,?_⟩
      intro k v h
      cases k <;> first | contradiction | exact Option.some.inj h
    | discharge =>
      refine ⟨_,final debt cash a ok.1,?_⟩
      intro k v h
      change discharge cash (settled debt cash) k = some v at h
      cases k <;> simp [discharge,settled,result,Nat.sub_sub_self (Nat.min_le_left cash debt)] at h ⊢ <;> exact h

theorem joint_iff : JointlyRealizable (RegistryModel.model (uses b debt cash) (Valid b)) ↔
    ∀ a, Valid b a → Admits b debt a := by
  constructor
  · intro joint a ok
    apply (criterion b debt cash a ok).mp
    exact (check_iff a _ ids keys (result debt cash) (by intro i; cases i <;> decide)
      (by intro k; cases k <;> decide) (valid b debt cash a ok) _ (Valid b)).mpr (joint a ok)
  · intro all a ok
    exact (check_iff a _ ids keys (result debt cash) (by intro i; cases i <;> decide)
      (by intro k; cases k <;> decide) (valid b debt cash a ok) (seed b debt cash a ok.1)
      (Valid b)).mp ((criterion b debt cash a ok).mpr (all a ok))

theorem unique (o : Ledger) (w : ∀ i, accepts (uses b debt cash i) a o) :
    o = result debt cash := by
  obtain ⟨x,h,l⟩ := w .distribution trivial
  obtain ⟨y,g,r⟩ := w .discharge trivial
  have eq := forced debt cash x h.1
  subst x
  have same : y = settled debt cash := by
    obtain ⟨z,hz,rfl⟩ := g.1
    cases forced debt cash z hz
    funext k
    cases k with
    | debt i => cases i <;> rfl
    | unapplied => rfl
  subst y
  funext k
  cases k
  · exact l .opening _ rfl
  · exact l .credited _ rfl
  · exact r .closing _ rfl
  · exact r .excess _ rfl

open PenaltyConsistency SuretyConsistency GuaranteeLossConsistency
open IndependentGuarantee.BeneficiaryLiability

def fine (h : CourtHistory) (reading : Penalty.MinimumUnitReading) : Basis :=
  ⟨⟨.security,4⟩,PUnit.unit,h,reading,id,rfl⟩

def filing (h : FilingBounds) : Basis :=
  ⟨⟨.security,11⟩,PUnit.unit,h,(),some,rfl⟩

def bankLoss (h : GuaranteeLossConsistency.History) : Basis :=
  ⟨⟨.security,19⟩,PUnit.unit,h,(),fun s => some s.bank,rfl⟩

def guarantor (h : GuaranteeResponseConsistency.Liability.Account) : Basis :=
  ⟨⟨.security,21⟩,PUnit.unit,h,(),fun x => some x.2,rfl⟩

theorem fine_iff (h : CourtHistory) (reading : Penalty.MinimumUnitReading) (ok : Valid (fine h reading) a) :
    Admits (fine h reading) debt a ↔
      (CourtAwardRange.awards h.accrued.amount h.floor reading).admits (some debt) := by
  rw [CourtAwardRange.awards_exact ⟨h,a.cut,a.knownThrough,reading⟩ ok.2]
  exact ⟨fun ⟨x,w,e⟩ => (show x = some debt from e) ▸ w,fun w => ⟨_,w,rfl⟩⟩

theorem filing_iff (h : FilingBounds) : Admits (filing h) debt a ↔
    min h.collectible h.lower ≤ debt ∧ debt ≤ min h.collectible (h.upper+h.concurrent) := by
  rw [← VariantEnumeration.interval_iff]
  have eq := VariantEnumeration.filings_iff ⟨h,a.cut,a.knownThrough,()⟩ debt
  apply Iff.trans _ eq.symm
  exact ⟨fun ⟨x,w,e⟩ => (Option.some.inj e) ▸ w,fun w => ⟨_,w,rfl⟩⟩

theorem bank_iff (h : GuaranteeLossConsistency.History) (ok : Valid (bankLoss h) a) :
    Admits (bankLoss h) debt a ↔
      match h.established with
      | some x => debt = x.bank
      | none => h.loss - (h.pockets.principal+h.pockets.surety) ≤ debt ∧ debt ≤ min h.loss h.pockets.bank := by
  have eq : Admits (bankLoss h) debt a ↔
      ∃ s, (feasible h.pockets h.loss s ∧ ∀ v, h.established = some v → v = s) ∧ s.bank = debt := by
    exact ⟨fun ⟨x,w,e⟩ => ⟨x,w.1,Option.some.inj e⟩,
      fun ⟨x,w,e⟩ => ⟨x,loss_witness ⟨h,a.cut,a.knownThrough,()⟩ ok.2 x w,congrArg some e⟩⟩
  rw [eq]
  cases known : h.established with
  | some x =>
    change _ ↔ debt = x.bank
    constructor
    · rintro ⟨s,⟨_,fixed⟩,rfl⟩
      rw [fixed x rfl]
    · intro e
      exact ⟨x,⟨ok.2.2 x known,fun _ he => (Option.some.inj he).symm⟩,e.symm⟩
  | none =>
    simp [feasible,Shares.total]
    constructor
    · rintro ⟨s,w,e⟩
      omega
    · intro w
      exact ⟨⟨debt,min (h.loss-debt) h.pockets.principal,h.loss-debt-h.pockets.principal⟩,
        by dsimp; omega,rfl⟩

theorem guarantor_iff (h : GuaranteeResponseConsistency.Liability.Account) :
    Admits (guarantor h) debt a ↔ ∃ flag, (VariantEnumeration.charge h flag).2 = debt := by
  have eq := VariantEnumeration.charges_iff ⟨h,a.cut,a.knownThrough,()⟩
  constructor
  · rintro ⟨x,w,e⟩
    have choices := (eq x).mpr w
    simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
    rcases choices with rfl|rfl
    · exact ⟨false,Option.some.inj e⟩
    · exact ⟨true,Option.some.inj e⟩
  · rintro ⟨flag,e⟩
    refine ⟨VariantEnumeration.charge h flag,(eq _).mp ?_,congrArg some e⟩
    cases flag <;> simp

end Obligations.Audit.SettlementPaths
