import Audit.BookNoticeRace
namespace Obligations.Audit.BookEarlySale
open Surety BookFill ClaimTransfer Consistency
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (q : Proposal K P) (t : Moment) (proved elapsed : Bool)

theorem beforeNotice (atTime : Moment) (prior : atTime.before t = true) :
    (sentNotice q t q.move.toParty proved elapsed).state q atTime = .ok .absent := by
  simp [sentNotice,Notice.state,prior,pure,Except.pure]

def response (proved elapsed : Bool) : NoticeState :=
  if proved then .effective else if elapsed then .oldAgain else .waitingForProof

theorem deliveredState (diff : q.move.toParty ≠ q.move.fromParty)
    (due : t.before q.move.effective = false) :
    (sentNotice q t q.move.toParty proved elapsed).state q t = .ok (response proved elapsed) := by
  have self : t.before t = false := by simp [Moment.before]
  simp [sentNotice,Notice.state,diff,due,self,pure,Except.pure,bind,Except.bind]
  change (if (if proved then some t else none).any (fun x => !t.before x) then (Except.ok NoticeState.effective : Except ClaimTransfer.Issue NoticeState)
    else if (if elapsed then some t else none).any (fun x => !t.before x) then Except.ok NoticeState.oldAgain
    else Except.ok NoticeState.waitingForProof) = Except.ok (response proved elapsed)
  cases proved <;> cases elapsed <;> simp [response,Option.any,self]

def asLink (s : NoticeState) : LinkReport K P :=
  ⟨q.id,q.move.toParty,s != .absent,true,s == .effective,elapsed⟩

def fromLetter (n : Notice K P) :=
  (n.state q t).map (asLink q elapsed)

variable (p : ConsecutivePayments K P) (d : Distribution) (m : Resale K P)
  (day : Nat) (cut : Moment) (g : DealFacts K P)
set_option quotPrecheck false
local notation "Q" => ((titleFile p d m cut g).proposal)
local notation "N" => sentNotice Q m.delivered m.buyer m.proved m.elapsed
local notation "L" => ((letter p m).history)

theorem noticeInput (deal : ResaleOK p d m day cut) :
    fromLetter Q m.delivered m.elapsed N = .ok (L).last := by
  unfold fromLetter
  have got : (N).state Q m.delivered = .ok (response m.proved m.elapsed) :=
    deliveredState Q _ _ _ deal.distinct deal.notified
  rw [got]
  cases m with
  | mk _ _ _ _ _ _ _ proof wait _ _ => cases proof <;> cases wait <;> rfl

theorem noticeAbsent (acct : BookFill.Collection K P d) (ok : TitleOK p d m cut g acct) :
    (N).state Q g.received = .ok .absent :=
  beforeNotice Q _ _ _ _ ok.receiptBefore

def readLetters (who : P) (xs : List (LinkReport K P)) :=
  (xs.foldl ClaimTransfer.Review.read {advice := {notifiedPayee := who}}).advice

theorem letterOutcome (extra : List (LinkReport K P)) (quiet : ∀ r ∈ extra, r.notified = false) :
    readLetters p.opening.terms.surety ((L).last :: extra) = notifiedValue p m := by
  let h := { (L) with suffix := extra }
  have eq := AssignmentNoticeConsistency.last_advice h ⟨rfl,quiet⟩
  refine eq.trans ?_
  cases m with
  | mk _ _ _ _ _ _ _ proof _ _ _ => cases proof <;> rfl

theorem ignoreStranger (n : Notice K P) (a : n.sender ≠ q.move.fromParty)
    (b : n.sender ≠ q.move.toParty) (ns : List (Notice K P)) (proofs : List (TransferProof K P)) :
    noticeResults (n :: ns) q t proofs = noticeResults ns q t proofs := by
  simp only [noticeResults,forIn,List.instForIn,List.forIn,List.forIn.loop,BookPointClaims.outsider n q t a b]
  rfl

end Obligations.Audit.BookEarlySale
