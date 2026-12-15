import Audit.BookProceedsRights
namespace Obligations.Audit.BookFill.Sales
open Consistency Composition BookReadings BookChronology Identity
open Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}
variable (p : ConsecutivePayments Id P) (pool : Balances) (xs : List Lot)
  (m : Resale Id P) (entry : Nat) (cut : Moment) (g : DealFacts Id P)

inductive Review where
  | consistent
  | simultaneous
  | changed
  deriving DecidableEq

def review (t : Moment) : Review :=
  if xs.any (fun x => decide (x.sold = t)) then .simultaneous
  else if total xs ≤ pool.originalCreditor ∨ total (prior xs t) = total xs then .consistent
  else .changed

theorem review_exact (t : Moment) :
    review pool xs t = .consistent ↔ separated xs t ∧
      (total xs ≤ pool.originalCreditor ∨ total (prior xs t) = total xs) := by
  have sep : separated xs t ↔ ¬ (xs.any fun x => decide (x.sold = t)) = true := by
    simp [separated,List.any_eq_true]
  rw [sep]
  unfold review
  split
  · next h => simp [h]
  next h => split <;> simp_all only [not_false_eq_true,and_self,true_and] <;> first | contradiction | simp_all

theorem between (t u : Moment) (le : u.before t = false) :
    total (prior xs t) ≤ total (xs.filter fun x => !u.before x.sold) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x ys ih =>
    unfold prior at *
    rw [List.filter_cons,List.filter_cons]
    split <;> split
    · simp only [total]; omega
    · next yes no =>
      simp [Moment.before] at yes no le
      omega
    · simp only [total]; omega
    exact ih

def afterLot (x : Lot) := splitAll pool (xs.filter fun y => !x.sold.before y.sold)

theorem unchanged_right (pass : review pool xs m.effective = .consistent)
    (x : Lot) (later : x.sold.before m.effective = false) :
    (afterLot pool xs x).remaining.surety = (splitAll pool xs).remaining.surety := by
  have bound := between xs m.effective x.sold later
  have cap := portion xs (fun y => !x.sold.before y.sold)
  have cond := ((review_exact ..).mp pass).2
  simp only [afterLot,split_exact,allocate]
  omega

theorem document_eq (d e : Distribution) (h : d.remaining.surety = e.remaining.surety) :
    document p d m cut g = document p e m cut g := by
  unfold document titleFile assigned
  simp only [h]

theorem every_lot (pass : review pool xs m.effective = .consistent)
    (doc : sameDocument p (splitAll pool xs) m cut g) (x : Lot)
    (later : x.sold.before m.effective = false) :
    sameDocument p (afterLot pool xs x) m cut g ∧
    assignedValue (afterLot pool xs x) m = assignedValue (splitAll pool xs) m := by
  have eq := unchanged_right pool xs m pass x later
  have right := (value_eq m _ _).mpr eq
  unfold sameDocument
  rw [document_eq p m cut g _ _ eq,right]
  exact ⟨doc,rfl⟩

end Obligations.Audit.BookFill.Sales
