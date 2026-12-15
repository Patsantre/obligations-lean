import Audit.BookNoticeCoverage
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def awardPosition (d : Distribution) (a : Nat) :=
  (noticedRace d).positionAt endDate endDate [ruling a]

def dueAfter (n a : Nat) := min 600 n - 100 - a

def awardTest (n a : Nat) : Bool :=
  match (awardPosition (sample n) a).toOption.join with
  | none => false
  | some p => decide (p.right = continued.id ∧ p.debtor = continued.debtor ∧
      p.holder = some continued.holder ∧ p.assigned = dueAfter n a ∧
      p.assigned + p.discharged = min 600 n ∧ p.actuallyReceived = 0)

end Obligations.Audit.BookEarlySale
