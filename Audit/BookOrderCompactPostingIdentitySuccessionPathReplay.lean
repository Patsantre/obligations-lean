import Audit.BookOrderCompactPostingIdentitySuccessionPathDecision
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

variable (c : Card P) (seen : Moment) (ch : ClaimTransfer.Character)
def replay (a : Layout P) : List (Deed P) → Except Failure (Layout P)
  | [] => .ok a
  | d :: ds => match readDeed seen ch d with
    | .error e => .error e
    | .ok s => if allows c s a then replay (write s a) ds else .error .wrongPosition

inductive Valid : Layout P → List (Deed P) → Layout P → Prop where
  | done (a) : Valid a [] a
  | step {a b d ds s} (proof : proven seen ch d s) (start : enabled c s a)
      (rest : Valid (write s a) ds b) : Valid a (d::ds) b

theorem replay_exact (a b : Layout P) (ds : List (Deed P)) :
    replay c seen ch a ds = .ok b ↔ Valid c seen ch a ds b := by
  constructor
  · induction ds generalizing a with
    | nil =>
      intro e
      cases e
      exact .done _
    | cons d ds ih =>
      rw [replay]
      cases h : readDeed seen ch d with
      | error => intro e; contradiction
      | ok s =>
        by_cases k : allows c s a = true
        · simp only [k,if_true]
          exact fun u => .step ((read_exact ..).mp h) ((allows_exact ..).mp k) (ih _ u)
        simp [k]
  intro h
  induction h with
  | done => rfl
  | step p k _ ih =>
    rw [replay,(read_exact ..).mpr p]
    simp only [(allows_exact ..).mpr k,if_true,ih]

theorem deterministic (a b b' : Layout P) (ds : List (Deed P))
    (h : Valid c seen ch a ds b) (k : Valid c seen ch a ds b') : b = b' :=
  Except.ok.inj (((replay_exact ..).mpr h).symm.trans ((replay_exact ..).mpr k))

theorem untouched (a b : Layout P) (ds : List (Deed P))
    (h : Valid c seen ch a ds b) (i : Nat) (k : ∀ d ∈ ds, ¬ inside (scope d) i) : b i = a i := by
  induction h with
  | done => rfl
  | @step a b d ds s p _ _ ih =>
    rw [ih (fun x m => k x (.tail _ m)),write,(recorded _ _ _ _ p).2]
    exact if_neg (k d (.head _))

end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
