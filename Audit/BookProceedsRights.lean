import Audit.BookProceedsPlan
namespace Obligations.Audit.BookFill.Sales
open Consistency Composition BookReadings BookChronology Identity
open Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}
variable (p : ConsecutivePayments Id P) (pool : Balances) (xs : List Lot)
  (m : Resale Id P) (entry : Nat) (cut : Moment) (g : DealFacts Id P)

def prior (xs : List Lot) (t : Moment) := xs.filter (fun x => x.sold.before t)
def atDate (t : Moment) := splitAll pool (prior xs t)
def separated (xs : List Lot) (t : Moment) := ∀ x ∈ xs, x.sold ≠ t

theorem portion (f : Lot → Bool) : total (xs.filter f) ≤ total xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x ys ih =>
    rw [List.filter_cons]
    split <;> simp only [total] <;> omega

theorem before_le (t : Moment) :
    (splitAll pool xs).remaining.surety ≤ (atDate pool xs t).remaining.surety := by
  have h : total (prior xs t) ≤ total xs := portion xs _
  simp only [atDate,split_exact,allocate]
  omega

theorem value_eq (d e : Distribution) :
    assignedValue d m = assignedValue e m ↔ d.remaining.surety = e.remaining.surety := by
  constructor
  · intro h
    have holder := congrArg (·.holderLeft) h
    have retained := congrArg (·.retainedLeft) h
    simp only [assignedValue] at holder retained
    omega
  intro eq
  unfold assignedValue
  rw [eq]

theorem same_right (t : Moment) :
    assignedValue (atDate pool xs t) m = assignedValue (splitAll pool xs) m ↔
      (atDate pool xs t).toSurety = (splitAll pool xs).toSurety := by
  have l := (conserved pool (prior xs t) ⟨none,.prohibited⟩).2.2.2
  have u := (conserved pool xs ⟨none,.prohibited⟩).2.2.2
  rw [value_eq]
  unfold atDate
  omega

theorem no_late_payment (t : Moment) (alive : 0 < (splitAll pool xs).remaining.surety) :
    (atDate pool xs t).toSurety = (splitAll pool xs).toSurety ↔
      total xs ≤ pool.originalCreditor ∨ total (prior xs t) = total xs := by
  have h : total (prior xs t) ≤ total xs := portion xs _
  simp only [atDate,split_exact,allocate] at alive ⊢
  omega

local notation "D" => splitAll pool xs
local notation "E" => atDate pool xs m.effective

theorem prior_valid (ok : ResaleOK p D m entry cut) : ResaleOK p E m entry cut :=
  {ok with positive := Nat.lt_of_lt_of_le ok.positive (before_le pool xs m.effective)}

theorem transfer_exact (ok : ResaleOK p D m entry cut) :
    Witness ClaimTransferConsistency.model (assigned p E m) (assignedValue D m) ↔
      total xs ≤ pool.originalCreditor ∨ total (prior xs m.effective) = total xs := by
  rw [assignment_exact _ _ _ _ _ (prior_valid p pool xs m entry cut ok),eq_comm,
    same_right,no_late_payment _ _ _ ok.positive]

theorem original_document (ok : ResaleOK p D m entry cut) (doc : sameDocument p D m cut g) :
    atMove (document p D m cut g) = some (assignedValue E m) ↔
      Witness ClaimTransferConsistency.model (assigned p E m) (assignedValue D m) := by
  unfold sameDocument at doc
  rw [doc,Option.some.injEq,assignment_exact _ _ _ _ _ (prior_valid p pool xs m entry cut ok)]

end Obligations.Audit.BookFill.Sales
