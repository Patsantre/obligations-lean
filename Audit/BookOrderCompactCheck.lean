import Audit.BookOrderCompactShared
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History

def units (lo : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => (lo+n) :: units lo n

theorem units_exact (lo n i : Nat) : i ∈ units lo n ↔ lo ≤ i ∧ i < lo+n := by
  induction n with
  | zero => exact iff_of_false (by intro h; contradiction) (by omega)
  | succ n ih => rw [units,List.mem_cons,ih]; omega

variable (watch : Q → Entry J)
def overlap (q r : Q) :=
  let lo := max (watch q).part.lo (watch r).part.lo
  let hi := min (watch q).part.hi (watch r).part.hi
  units lo (hi-lo)

theorem overlap_exact (q r : Q) (i : Nat) :
    i ∈ overlap watch q r ↔ seen watch q i ∧ seen watch r i := by
  simp only [overlap,units_exact,seen]
  omega

def testPair (p : Q × Q) (f : J → Amounts) :=
  let q := watch p.1
  let r := watch p.2
  if q.debt = r.debt ∧ r.time.before q.time = false then
    (overlap watch p.1 p.2).all fun i =>
      decide (f q.file q.debt q.time ⟨i,i+1⟩ = 1 → f r.file r.debt r.time ⟨i,i+1⟩ = 1)
  else true

theorem testPair_exact (p : Q × Q) (f : J → Amounts) :
    testPair watch p f = true ↔ links watch p f := by
  simp only [testPair,links,respects,paid]
  split
  · rename_i h
    simp only [List.all_eq_true,overlap_exact,decide_eq_true_eq]
    exact ⟨fun k _ _ i m n => k i ⟨m,n⟩,fun k i m => k h.1 h.2 i m.1 m.2⟩
  rename_i h
  exact iff_of_true rfl (fun e k => False.elim (h ⟨e,k⟩))

variable [DecidableEq J] (files : J → Dossier P B)

theorem check105 : shared watch files ↔
    ∀ ids qs, inspect files (ends watch) (testPair watch) ids qs = true := by
  have e : (fun p f => testPair watch p f = true) = links watch :=
    funext fun p => funext fun f => propext (testPair_exact watch p f)
  rw [shared_iff,← e]
  exact all105 _ _ _ (by rw [e]; exact localLinks watch)

end History
end Obligations.Audit.FiniteConsistency
