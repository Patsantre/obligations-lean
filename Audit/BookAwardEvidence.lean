import Audit.BookAwardRead
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

open Priority

def earnedRisk (d : Distribution) : Risk String String :=
  ⟨⟨"уступка","Ц",provedIV.effective,faceAmount d⟩,"Ф",150,true,false⟩

def riskFromReceipt (d : Distribution) :=
  (noticedRace d).riskAt examined.receipt enteredIV.knowledge endDate endDate endDate

def reviewWithoutCredit (d : Distribution) :=
  fun facts => (noticedRace d).positionAt endDate endDate facts

def relies := {ruling 150 with basis := Protection.reliedOnLetter}

def needsProof (x : Except Priority.Problem (Option (Bargain.Position String String Unit))) :=
  match x with
  | .error .debtorEvidence => true
  | _ => false

def checkEvidence (n : Nat) :=
  let d := sample n
  let check := reviewWithoutCredit d
  (match riskFromReceipt d with
    | .ok (some r) => decide (r = earnedRisk d)
    | _ => false) &&
  needsProof (check []) && needsProof (check [ruling 0,ruling 150]) &&
  needsProof (check [ruling 151]) && needsProof (check [relies])

theorem testEvidence : checkEvidence 500 = true := rfl

end Obligations.Audit.BookEarlySale
