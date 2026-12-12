import Audit.SettlementReview

namespace Obligations.Audit.SettlementSeries
open Consistency Composition SettlementPaths SettlementReview PaymentConsistency PaymentDischargeConsistency

/-- Отдельные квитанции по одному требованию на одном срезе.
Повтор номера с той же суммой не меняет итог. Разные суммы требуют сверки. -/
structure Receipt where
  id : Nat
  cash : Nat
  deriving DecidableEq

def total : List Receipt → Nat
  | [] => 0
  | p :: ps => total ps + if ps.any (fun q => q.id == p.id) then 0 else p.cash

def coherent (ps : List Receipt) :=
  ∀ p ∈ ps, ∀ q ∈ ps, p.id = q.id → p.cash = q.cash

def ledger (n : Option Nat) (paid : Nat) : Ledger :=
  match n with
  | none => openLedger
  | some d => result d paid

variable (r : SettlementReview.Record) (a : Date)
abbrev Answer := (Paragraphs.instanceAt (basis r).number (basis r).args).Outcome

def Snapshot (x : Answer r) (paid : Nat) :=
  let n := (basis r).value x
  ∃ out, Witness (assessmentModel r paid n) a out ∧ original r paid n out = some x ∧
    out.1 = ledger n paid

theorem snapshot (ok : Valid (basis r) a) (x : Answer r)
    (w : Witness (Paragraphs.instanceAt (basis r).number (basis r).args).model (atCut (basis r) a) x)
    (paid : Nat) : Snapshot r a x paid := by
  obtain ⟨out,h,kept,_⟩ := preserve_basis r paid a _ ok x w rfl
  refine ⟨out,h,kept,?_⟩
  generalize (basis r).value x = n at *
  cases n with
  | none => exact funext (h.1.2.2 rfl)
  | some d =>
    exact unique (basis r) d paid a out.1
      ((RegistryModel.witness_iff _ (Valid (basis r)) a _).mp ⟨out.2,h.1.1,h.2⟩)

def Step (n : Option Nat) (paid cash : Nat) : Prop :=
  match n with
  | none => ledger n (paid + cash) = openLedger
  | some d =>
    let left := d - min paid d
    let credit := min cash left
    Witness distribution (pay left a credit) (shares left cash) ∧
    Witness settlement (pay left a cash) (settled left cash) ∧
    min (paid + cash) d = min paid d + credit ∧
    d - min (paid + cash) d = left - credit ∧
    (paid + cash) - min (paid + cash) d = (paid - min paid d) + (cash - credit)

theorem step (clock : a.knownThrough.before a.cut = false) (n paid cash) :
    Step a n paid cash := by
  cases n with
  | none => rfl
  | some d =>
    refine ⟨dist _ _ _ clock,SettlementPaths.final _ _ _ clock,?_,?_,?_⟩ <;> dsimp <;> omega

theorem series (ok : Valid (basis r) a) :
    ∃ x : Answer r, ((basis r).value x = none ↔ missing r = true) ∧
      (∀ ps, Snapshot r a x (total ps)) ∧
      ∀ p ps, coherent (p :: ps) →
        (p ∈ ps → total (p :: ps) = total ps) ∧
        (p ∉ ps → total (p :: ps) = total ps + p.cash ∧
          Step a ((basis r).value x) (total ps) p.cash) := by
  obtain ⟨x,w,gap,_⟩ := before_payment r a ok
  refine ⟨x,gap,fun ps => snapshot r a ok x w _,?_⟩
  intro p ps agree
  have seen : ps.any (fun q => q.id == p.id) = true ↔ p ∈ ps := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨q,h,e⟩
      have eq := of_decide_eq_true (show decide (q.id = p.id) = true from by simpa using e)
      have money := agree q (.tail _ h) p (.head _) eq
      have same : q = p := by cases q; cases p; simp_all
      exact same ▸ h
    · intro h; exact ⟨p,h,by simp⟩
  constructor
  · intro h; simp [total,seen,h]
  · intro h; exact ⟨by simp [total,seen,h],step a ok.1 _ _ _⟩

def check (ps : List Receipt) := ps.all fun p =>
  ps.all fun q => decide (p.id = q.id → p.cash = q.cash)

theorem check_iff (ps : List Receipt) : check ps = true ↔ coherent ps := by
  simp only [check,coherent,List.all_eq_true,decide_eq_true_eq]

/-- Внешний none означает конфликт документов. Внутренний none в поле
ведомости сохраняет пробел при согласованных документах. -/
def read (n : Option Nat) (ps : List Receipt) : Option Ledger :=
  if check ps then some (ledger n (total ps)) else none

theorem read_iff (n : Option Nat) (ps : List Receipt) (o : Ledger) :
    read n ps = some o ↔ coherent ps ∧ ledger n (total ps) = o := by
  simp [read,← check_iff]

theorem accepted (ok : Valid (basis r) a) :
    ∃ x : Answer r, ((basis r).value x = none ↔ missing r = true) ∧
      ∀ ps o, read ((basis r).value x) ps = some o ↔
        coherent ps ∧ ∃ out, Witness (assessmentModel r (total ps) ((basis r).value x)) a out ∧
          original r (total ps) ((basis r).value x) out = some x ∧ out.1 = o := by
  obtain ⟨x,gap,snap,_⟩ := series r a ok
  refine ⟨x,gap,?_⟩
  intro ps o
  rw [read_iff]
  constructor
  · rintro ⟨good,rfl⟩; exact ⟨good,snap ps⟩
  · rintro ⟨good,out,h,_,rfl⟩
    refine ⟨good,Eq.symm ?_⟩
    generalize (basis r).value x = n at *
    cases n with
    | none => exact funext (h.1.2.2 rfl)
    | some d =>
      exact unique (basis r) d (total ps) a out.1
        ((RegistryModel.witness_iff _ (Valid (basis r)) a _).mp ⟨out.2,h.1.1,h.2⟩)

theorem examples :
    read (some 7) [⟨1,3⟩,⟨2,3⟩,⟨1,3⟩] = some (result 7 6) ∧
    read (some 7) [⟨1,3⟩,⟨1,4⟩] = none ∧
    read none [⟨1,3⟩,⟨2,4⟩] = some openLedger ∧
    read (some 7) [⟨1,3⟩,⟨2,5⟩] = some (result 7 8) :=
  ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.SettlementSeries
