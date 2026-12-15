import Audit.BookClaimRelease
import Lean.Meta.Tactic.Unfold
namespace Obligations.Audit.BookClaimReleaseTerms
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
open Lean in
elab "releaseImpl%" id:ident : term => do
  let n := Name.num `_private.Obligations.Forgiveness 0 ++ `Obligations.Forgiveness ++ id.getId
  return mkConst n

open Lean Elab Tactic in
elab "unfoldRelease " id:ident : tactic => do
  let n := Name.num `_private.Obligations.Forgiveness 0 ++ `Obligations.Forgiveness ++ id.getId
  liftMetaTactic1 fun g => Lean.Meta.unfoldTarget g n

abbrev evaluate := releaseImpl% Release.activation
abbrev yes : ClaimTransfer.Statutory.Evidence := .decided true (day 0)
def offer (byMain intact : Bool) : Release String :=
  {id := "conditional",main := if byMain then price else main,
   formation := .signed (day 19) yes, creditorAssented := yes, otherwiseValid := yes,
   thirdPartyRightsIntact := .decided intact (day 0),
   donativeIntent := .decided false (day 0), giftPermitted := .pending,
   conditionalOnPayment := some (if byMain then main else price,day 20)}

theorem rights (byMain : Bool) :
    (offer byMain false).permitted (day 20) = some false :=
  Forgiveness.infringedRightsPreventRelease _ _ rfl

theorem veto (b : Ledger) (byMain : Bool) :
    evaluate (offer byMain false) b (day 20) (day 20) = .ok (.ineffective,none) := by
  unfold evaluate
  unfoldRelease Release.activation
  rw [rights]
  rfl

theorem missed (b : Ledger) (h : fullPayment b main (day 20) (day 20) = .ok none) :
    evaluate (offer true true) b (day 20) (day 20) = .ok (.conditionFailed,none) := by
  unfold evaluate
  unfoldRelease Release.activation
  simp only [offer,if_true,Option.some.injEq]
  erw [h]
  rfl

theorem paid (b : Ledger) (h : fullPayment b price (day 20) (day 20) = .ok (some (day 12))) :
    evaluate (offer false true) b (day 20) (day 20) = .ok (.confirmed,some (day 19)) := by
  unfold evaluate
  unfoldRelease Release.activation
  simp only [offer,Bool.false_eq_true,if_false]
  erw [h]
  rfl

def expect (byMain intact : Bool) : Status × Option Surety.Moment :=
  if intact then
    if byMain then (.conditionFailed,none) else (.confirmed,some (day 19))
  else (.ineffective,none)

theorem decision (v : View) (o : Result) (p : possible v o) (byMain intact : Bool) :
    evaluate (offer byMain intact) o.2.book (day 20) (day 20) = .ok (expect byMain intact) := by
  obtain ⟨m,c⟩ := (BookClaimRelease.allBooks v o p).1.2.1
  cases intact
  · exact veto _ _
  cases byMain
  · exact paid _ c
  · exact missed _ m

end Obligations.Audit.BookClaimReleaseTerms
