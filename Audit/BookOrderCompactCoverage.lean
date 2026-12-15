import Audit.BookOrderCompactHistory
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

open scoped Classical
noncomputable def amount (a : State) (d : DebtId) (t : Moment) (p : Portion) :=
  unitSum (fun i => if a d t i then 1 else 0) p.lo (p.hi-p.lo)

theorem one (vs : List (Voucher P)) (d : DebtId) (t : Moment) (i : Nat) :
    answer vs d t ⟨i,i+1⟩ = 1 ↔ (throughDate (ledger vs) d t).any (·.has i) = true := by
  change Portion.covered ⟨i,i+1⟩ _ = 1 ↔ _
  rw [covered_exact]
  simp only [show i+1-i=1 by omega,unitSum,Nat.add_zero,Nat.zero_add]
  split <;> simp_all

theorem amount_exact (watch : Q → Entry J) (docs : J → List (Voucher P)) (a : State)
    (ok : matchesState watch (fun j => answer (docs j)) a) (q : Q)
    (p : Portion) (inside : ∀ i, p.lo ≤ i → i < p.hi → seen watch q i) :
    amount a (watch q).debt (watch q).time p =
    answer (docs (watch q).file) (watch q).debt (watch q).time p := by
  let spans := throughDate (ledger (docs (watch q).file)) (watch q).debt (watch q).time
  change unitSum _ _ _ = p.covered spans
  rw [covered_exact]
  generalize h : p.hi - p.lo = n
  have bound : n ≤ p.hi - p.lo := Nat.le_of_eq h.symm
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unitSum,unitSum,ih (by omega)]
    have e := (ok q (p.lo+n) (inside _ (by omega) (by omega))).trans (one _ _ _ _)
    change a _ _ _ ↔ spans.any (·.has (p.lo+n)) = true at e
    simp only [e]

theorem amount_inc (a : State) (inc : increasing a) (d : DebtId) (s t : Moment)
    (h : t.before s = false) (p : Portion) : amount a d s p ≤ amount a d t p := by
  unfold amount
  generalize p.hi-p.lo = n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [unitSum,unitSum]
    apply Nat.add_le_add ih
    split
    · rename_i k
      rw [if_pos (inc _ _ _ _ h k)]
      exact Nat.le_refl _
    exact Nat.zero_le _

end History
end Obligations.Audit.FiniteConsistency
