import Audit.BookProceedsGapTests
namespace Obligations.Audit.BookFill.Sales.Timed
open Consistency Composition BookReadings BookChronology Identity Events Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P]

abbrev Order := Lot → Bool
def includeAt (t : Moment) (o : Order) (x : Lot) :=
  x.sold.before t || (decide (x.sold = t) && o x)

variable (b : Balances) (xs : List Lot) (m : Resale Id P)
def portionAt (o : Order) := splitAll b (xs.filter (includeAt m.effective o))
def result (o : Order) := assignedValue (portionAt b xs m o) m

theorem monotone (u v : Lot → Bool) (h : ∀ x, u x = true → v x = true) :
    total (xs.filter u) ≤ total (xs.filter v) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x ys ih =>
    cases a : u x with
    | true => simp only [List.filter_cons,a,h x a,if_true,total]; omega
    | false =>
      cases e : v x <;> simp [List.filter_cons,a,e,total] <;> omega

theorem bounds (o : Order) :
    let n := fun u => (portionAt b xs m u).remaining.surety
    (splitAll b xs).remaining.surety ≤ n (fun _ => true) ∧
    n (fun _ => true) ≤ n o ∧ n o ≤ n (fun _ => false) := by
  let f := includeAt m.effective
  have a := portion xs (f (fun _ => true))
  have c := monotone xs (f o) (f (fun _ => true)) (by
    intro x; simp [f,includeAt]; intro h; exact h.imp_right And.left)
  have d := monotone xs (f (fun _ => false)) (f o) (by
    intro x; simp [f,includeAt]; exact Or.inl)
  simp only [portionAt,split_exact,allocate]
  simp only [f] at a c d
  omega

theorem independent :
    (∀ u v, result b xs m u = result b xs m v) ↔
      result b xs m (fun _ => false) = result b xs m (fun _ => true) := by
  refine ⟨fun h => h _ _,?_⟩
  unfold result
  intro eq u v
  rw [value_eq] at eq ⊢
  have a := (bounds b xs m u).2
  have c := (bounds b xs m v).2
  simp only at a c
  omega

theorem strict :
    portionAt b xs m (fun _ => false) = atDate b xs m.effective := by
  unfold portionAt includeAt atDate prior
  simp

end Obligations.Audit.BookFill.Sales.Timed
