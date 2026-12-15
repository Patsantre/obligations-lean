import Audit.BookSettledDecision
import Audit.BookPointClaimsTitle
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def sentNotice {K P : Type} (q : Proposal K P) (t : Moment) (sender : P) (proved elapsed : Bool) :
    Notice K P :=
  {deal := q.id, right := q.move.right, sender, addressedTo := q.move.debtor,
   namedCreditor := q.move.toParty, identifiesScope := true, form := .signedPaper,
   sent := t, delivery := .received t, confirmed := if proved then some t else none,
   mayPayOldAgain := if elapsed then some t else none}

def buyerNotice (d : Distribution) :=
  sentNotice (titleFile limited d provedIV endDate enteredIV).proposal
    provedIV.delivered provedIV.buyer provedIV.proved provedIV.elapsed

def noticedRace (d : Distribution) :=
  let a := portionRace limited d provedIV 5 endDate enteredIV examined.receipt examined.firstPrice examined.rivalPrice
  {a with history := {a.history with notices := [buyerNotice d]}}

def afterNotice (d : Distribution) :=
  (noticedRace d).positionAt endDate endDate examined.findings

def testNotice (n : Nat) : Bool :=
  match (afterNotice (sample n)).toOption.join with
  | none => n == 0
  | some r => decide (0 < n ∧ r.right = continued.id ∧ r.debtor = continued.debtor ∧
      r.holder = some continued.holder ∧ r.assigned = amountOf n ∧
      r.assigned + r.discharged = min 600 n)

end Obligations.Audit.BookEarlySale
