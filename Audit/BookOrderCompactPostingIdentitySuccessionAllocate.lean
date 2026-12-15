import Audit.BookOrderCompactPostingIdentitySuccessionVolume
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
namespace Posting
open Refunds
namespace IdentityCheck
namespace Succession
variable (qs : List (Demand P)) (d : DebtId) (t : Moment)

def inBlock (p : Portion) (n : Nat) :=
  unitSum (fun i => if claimed qs d t i && p.has i then 1 else 0) 0 n

theorem block_limit (p : Portion) (n : Nat) :
    inBlock qs d t p n ≤ p.hi - p.lo := by
  have bound : inBlock qs d t p n ≤ unitSum (fun i => if p.has i then 1 else 0) 0 n := by
    simp only [inBlock,Bool.and_eq_true]
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      rw [unitSum,unitSum,Nat.zero_add]
      cases h : claimed qs d t n <;> cases k : p.has n <;> simp [h,k] <;> omega
  rw [unitSum_piece] at bound
  omega

theorem allocation (x y : Portion) (n : Nat)
    (partition : ∀ i, claimed qs d t i = true → (x.has i = true ↔ y.has i = false))
    :
    volume qs d t n = inBlock qs d t x n + inBlock qs d t y n := by
  unfold volume inBlock
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unitSum,unitSum,unitSum,ih,Nat.zero_add]
    cases h : claimed qs d t n with
    | false => simp
    | true =>
      have u := partition n h
      cases a : x.has n <;> cases b : y.has n <;> simp [a,b] at u ⊢ <;> omega

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
