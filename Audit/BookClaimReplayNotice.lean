import Audit.BookClaimReplayChain
import Audit.ForgivenessConsentConsistency
namespace Obligations.Audit.BookClaimReplayNotice
open BookClaimSetoff (Timing)
open BookOverdue (day)
open BookClaimBook
open BookClaimHistory (Ledger)
open BookClaimHistoryRows (ledger)
open AssignedSetoff (Reading)
open BookClaimPolicyModel (View possible)
open BookClaimBookModel (Input Result)
open BookClaimSetoffJoint (banned unresolved enabled)
open BookClaimConcurrentJoint (outcome)
open Forgiveness (Release Status fullPayment)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open BookClaimReleaseTerms BookClaimReleaseRun
open Forgiveness (Document)
open Surety (Moment)
open BookClaimReplay
open BookClaimReplayOne BookClaimReplayQueue
open BookClaimReplayDates
open BookClaimReplayLoop
open BookClaimReplayArchive
open BookClaimReplayChain

def notice (objection intact : Bool) : Release String :=
  let id := "release-by-notice"
  let n : Forgiveness.Notice String := {
    sent := day 18, delivery := .received 19, receivedAsStated := yes,
    replyUntil := day 22, checkedThrough := day 23, objections := if objection then
      [⟨id,main.debtor,main.creditor,day 21,.decided true (day 23)⟩] else []}
  {offer false intact with id,formation := .byNotice n,conditionalOnPayment := none}

def before (intact : Bool) : Status × Option Moment :=
  if intact then (.presumed,some (day 19)) else (.ineffective,none)

def after (objection intact : Bool) : Status × Option Moment :=
  if objection then (.objected,none) else if intact then (.confirmed,some (day 19)) else (.ineffective,none)

theorem stages (b : Ledger) (objection intact : Bool) :
    evaluate (notice objection intact) b (day 20) (day 20) = .ok (before intact) ∧
    evaluate (notice objection intact) b (day 20) (day 22) =
      (if objection then .error (.factNeeded "release-by-notice") else .ok (after false intact)) ∧
    evaluate (notice objection intact) b (day 20) (day 23) = .ok (after objection intact) := by
  cases objection <;> cases intact <;> exact ⟨rfl,rfl,rfl⟩

theorem pending (b : Ledger) (intact : Bool) (init : ready b (day 20)) :
    (notice true intact).apply b (day 20) (day 22) =
      .error (.factNeeded "release-by-notice") := by
  rw [once _ b (day 20) (day 22) init.2.1 init.1 rfl]
  cases intact <;> rfl

theorem objected (b : Ledger) (intact : Bool) (init : ready b (day 20)) :
    (notice true intact).apply b (day 20) (day 23) =
      .ok ⟨.objected,none,{b with releases := [.single (notice true intact)]}⟩ := by
  rw [once _ b (day 20) (day 23) init.2.1 init.1 rfl]
  have stop : record (notice true intact) b (day 20) (day 23) =
      .ok ⟨.objected,none,b.throughDate (day 20)⟩ := by cases intact <;> rfl
  rw [stop,init.2.2]
  rfl

open ForgivenessConsentConsistency (Route Outcome)
def localView (objection intact : Bool) : Consistency.Assessment (Bool × Bool) Unit :=
  ⟨(objection,intact),day 2,day 6,()⟩

theorem aligned (b : Ledger) (objection intact : Bool) :
    ∃ x : Outcome,
      (∀ route : Route, ForgivenessConsentConsistency.model.derives
        (localView objection intact) route () (.ok x)) ∧
      evaluate (notice objection intact) b (day 20) (day 23) =
        .ok (x.1, x.2.1.map (fun _ => day 19)) := by
  obtain ⟨_,direct,replayed⟩ := ForgivenessConsentConsistency.reevaluation objection intact
  refine ⟨(if objection then (.objected,none,3) else if intact then (.confirmed,some (day 2),1)
    else (.ineffective,none,3)),?_,?_⟩
  · intro route
    cases route
    · exact direct.symm
    · exact replayed.symm
  · rw [(stages b objection intact).2.2]
    cases objection <;> cases intact <;> rfl

end Obligations.Audit.BookClaimReplayNotice
