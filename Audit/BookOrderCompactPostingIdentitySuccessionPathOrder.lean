import Audit.BookOrderCompactPostingIdentitySuccessionPathTime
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
namespace Path

variable (s t : Step P) (a : Layout P)
def separate := ∀ i, inside s.part i → ¬inside t.part i

theorem commute (k : separate s t) : write t (write s a) = write s (write t a) := by
  funext i
  by_cases h : inside s.part i
  · simp [write,h,k i h]
  simp [write,h]

theorem disjoint (c : Card P) (k : separate s t) :
    enabled c t (write s a) ↔ enabled c t a := by
  have same (i) (m : inside t.part i) : write s a i = a i :=
    if_neg (fun h => k i h m)
  simp only [enabled]
  refine and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun _ =>
    and_congr_right (fun _ => forall_congr' (fun i => forall_congr' (fun h => ?_))))))
  simp only [permits,same i h]

theorem overlap (c : Card P) (h : enabled c t (write s a)) (i : Nat)
    (u : inside s.part i) (v : inside t.part i) :
    s.next = t.prior ∧ s.effective.before t.start = true := by
  have k := h.2.2.2.2 i v
  simpa [permits,write,u,Option.all] using k

theorem swap (c : Card P) (seen : Moment) (ch : ClaimTransfer.Character)
    (d e : Deed P) (ds : List (Deed P)) (b : Layout P)
    (k : ∀ i, inside (scope d) i → ¬inside (scope e) i)
    (v : Valid c seen ch a (d::e::ds) b) : Valid c seen ch a (e::d::ds) b := by
  cases v with
  | @step _ _ _ _ x p u rest =>
    cases rest with
    | @step _ _ _ _ y q w r =>
      have sep : separate x y := by
        unfold separate
        rw [(recorded _ _ _ _ p).2,(recorded _ _ _ _ q).2]
        exact k
      have symm : separate y x := fun i j l => sep i l j
      rw [commute _ _ _ sep] at r
      exact .step q ((disjoint _ _ _ _ sep).mp w) (.step p ((disjoint _ _ _ _ symm).mpr u) r)

end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
