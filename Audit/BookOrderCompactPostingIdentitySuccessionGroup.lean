import Audit.BookOrderCompactPostingIdentitySuccessionSweep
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
variable (reg : Register P) (z : Snapshot P) (r : Setoff.Result P) (q : Demand P)

def group : List (Demand P) → List (Span P) → Prop
  | [], [] => True
  | x :: xs, s :: ss => inspected reg z r x s ∧ group xs ss
  | _, _ => False

def sweepAll : List (Demand P) → Except Issue (List (Span P) × Bool)
  | [] => .ok ([],true)
  | x :: xs => do
    let a ← sweep reg z r x
    let b ← sweepAll xs
    return (a.1 :: b.1,a.2 && b.2)

theorem group_exact (xs : List (Demand P)) (ss : List (Span P)) :
    sweepAll reg z r xs = .ok (ss,true) ↔ group reg z r xs ss := by
  induction xs generalizing ss with
  | nil => cases ss <;> simp [sweepAll,group]
  | cons x xs ih =>
    cases ss with
    | nil =>
      cases h : sweep reg z r x <;> cases k : sweepAll reg z r xs <;>
        simp [sweepAll,h,k,group,bind,Except.bind,pure,Except.pure]
    | cons s ss =>
      have decomp {A : Type} (a : A × Bool) (x : A) : a = (x,true) ↔ a.1 = x ∧ a.2 = true := by
        cases a; simp
      rw [group,← sweep_exact,← ih]
      cases h : sweep reg z r x <;> cases k : sweepAll reg z r xs <;>
        simp [sweepAll,h,k,bind,Except.bind,pure,Except.pure,decomp,and_assoc,and_comm,and_left_comm]

theorem member (xs : List (Demand P)) (ss : List (Span P))
    (ok : group reg z r xs ss) (h : q ∈ xs) :
    ∃ s ∈ ss, inspected reg z r q s := by
  induction xs generalizing ss with
  | nil => contradiction
  | cons x xs ih =>
    cases ss with
    | nil => contradiction
    | cons s ss =>
      rcases List.mem_cons.mp h with rfl|e
      · exact ⟨_,.head _,ok.1⟩
      obtain ⟨w,m,k⟩ := ih _ ok.2 e
      exact ⟨w,.tail _ m,k⟩

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
