import Audit.BookSetoffProofStages
namespace Obligations.Audit.BookSetoffProof
open AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open BookFill.Sales.Timed.OrderAudit.Timeline.Mixed.Proceedings
variable {P : Type} [DecidableEq P]

open Setoff (Stage Working)
theorem unchanged (cut : Moment) {b : Discharge.Book String P} (xs : List (Stage P))
    (w z : Working b cut) (gap : screenedAt none xs)
    (steps : Setoff.PostedInSequence cut xs w z) : w = z := by
  induction xs generalizing w with
  | nil => exact steps
  | cons s xs ih =>
    obtain ⟨u,act,_,tail⟩ := steps
    exact (unknown_same cut s w u (gap s (.head _)) act).trans
      (ih u (fun x h => gap x (.tail _ h)) tail)

theorem required (b : Discharge.Book String P) (n : Setoff.Notice P)
    (holder : P) (cut : Moment) (l : Setoff.Result P) (date : n.delivered = some cut)
    (run : Setoff.postAssigned b n holder cut = .ok l) (written : l.entries ≠ []) :
    permission n holder cut = some true := by
  by_cases ok : permission n holder cut = some true
  · exact ok
  obtain ⟨xs,h,last,steps,rfl⟩ := (PostingPlan.posted b n holder cut date l).mp run
  have gap := no_permission n holder cut _ ok xs h
  have eq := unchanged cut _ _ _ (fun s m => gap s (SetoffStages.source xs s m)) steps
  cases eq
  exact False.elim (written rfl)

theorem from_execution (b : Discharge.Book String P) (n : Setoff.Notice P)
    (holder : P) (cut : Moment) (l : Setoff.Result P) (date : n.delivered = some cut)
    (steps : Execution b n holder cut l) (written : l.entries ≠ []) :
    permission n holder cut = some true := by
  rcases steps with initial|⟨_,x,y,h|h⟩
  · have e := Setoff.withoutNotice (Setoff.sourceBook b [n.id]) cut
    rw [initial] at e
    exact False.elim (written (Except.ok.inj e))
  · exact required _ (limited n x y) holder cut l date h written
  · exact required _ (limited {n with activeEarlyByLaw := none} x y) holder cut l date h written

theorem documented {I : Type} [DecidableEq I] (c : ClaimTransfer.Denominated P I)
    (b : Discharge.Book String P) (basis : Basis P) (n : Setoff.Notice P)
    (reading : Reading) (awareness earlyScope) (r : Result P)
    (run : assessOn c b basis n reading awareness earlyScope = .ok (some r))
    (written : r.ledger.entries ≠ []) :
    ∃ cut, n.delivered = some cut ∧ n.active.limitationExpired.atTime cut = some false ∧
      n.deliveryProved.atTime cut = some true ∧ n.validDeclaration.atTime cut = some true := by
  obtain ⟨⟨cut,_,hit,_⟩,trace⟩ := assessed_execution _ _ _ _ _ _ _ _ run
  obtain ⟨_,_,_,steps⟩ := (trace cut hit).2
  exact ⟨cut,hit,clear _ _ _ (from_execution _ _ _ _ _ hit steps written)⟩
end Obligations.Audit.BookSetoffProof
