import Audit.BookEventFilings
namespace Obligations.Audit.BookFill.Events
open Consistency Composition BookReadings BookChronology Identity
open Surety Security
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}

abbrev Debt (Id : Type) := Id × Id

def debtOf (p : ConsecutivePayments Id P) : Debt Id :=
  (p.opening.loan.id,p.opening.terms.id)

structure Sale (Id : Type) where
  debt : Debt Id
  paymentDay : Nat
  sold : Moment
  reported : Nat
  split : Distribution

structure Journal (Id P : Type) where
  payments : List (ConsecutivePayments Id P)
  sales : List (Sale Id)

def unique {α : Type} : List α → Option α
  | [x] => some x
  | _ => none

variable (j : Journal Id P)
def payment (debt : Debt Id) (day : Nat) :=
  unique (j.payments.filter fun p => decide (debtOf p = debt ∧ p.suretyPayment.day = day))

def available (debt : Debt Id) (cut : Moment) (day : Nat) (s : Sale Id) :=
  decide (s.debt = debt ∧ s.paymentDay ≤ s.sold.day ∧ s.sold.day ≤ s.reported ∧
    s.reported ≤ day ∧ cut.before s.sold = false)

def saleAt (debt : Debt Id) (cut : Moment) (day : Nat) :=
  let entries := j.sales.filter (available debt cut day)
  unique (entries.filter fun s => entries.all fun t => decide (t.reported ≤ s.reported))

def reconstruct (debt : Debt Id) (cut : Moment) (day : Nat) :
    Option (ConsecutivePayments Id P × PostedPayments Id P) := do
  let s ← saleAt j debt cut day
  let p ← payment j debt s.paymentDay
  let paid ← p.post.toOption
  pure (p,receive paid s.sold.day s.split)

def recorded (d : Identity.Case Id P r) :=
  payment j (debtOf d.p) d.p.suretyPayment.day = some d.p ∧
  reconstruct j (debtOf d.p) d.cut d.day = some (d.p,d.out)

variable (ds : I → Identity.Case Id P r)

theorem facts (read : ∀ i, recorded j (ds i)) : consistentFacts ds (fun _ => []) := by
  constructor
  · intro i k same
    have debt : debtOf (ds i).p = debtOf (ds k).p := Prod.ext same.1.1 same.1.2
    have a := (read i).1
    rw [debt,same.2,(read k).1] at a
    exact (Option.some.inj a).symm
  intro i k same
  have debt : debtOf (ds i).p = debtOf (ds k).p := Prod.ext same.1.1 same.1.2
  have a := (read i).2
  rw [debt,same.2.1,same.2.2,(read k).2] at a
  obtain ⟨p,out⟩ := Prod.mk.inj (Option.some.inj a).symm
  exact ⟨congrArg (·.file) out,congrArg (·.demand) p,congrArg (·.imputation) p,rfl⟩

theorem journal_exact (tie : I → I → Topic → Prop) (read : ∀ i, recorded j (ds i)) :
    JointlyRealizable (simultaneous105 ds (links ds) (historiesFrom ds) tie) ↔
      finiteSelections ds tie := by
  rw [filings_exact ds tie (facts j ds read),finite105 ds tie (facts j ds read)]

end Obligations.Audit.BookFill.Events
