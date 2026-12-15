import Audit.BookReviewCutsComplete
import Audit.BookPauseLetters
import Audit.BookSecurityGapsCore
namespace Obligations.Audit.BookPauseCuts
open IndependentGuarantee IndependentGuarantee.GuaranteeResponse
open BookReviewCuts
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def pause (start : Moment) (proof : Option Bool) (days : Nat) : Hold Nat :=
  ⟨start,.days days,[⟨.unreliableAnnex 1 0,some ⟨32,1⟩,proof⟩],none,none⟩

def proceeding (start : Moment) (proof : Option Bool) (days : Nat) : Proceedings Nat Nat :=
  {guarantee := 100,demand := 17,hold := some (pause start proof days)}

def hold := proceeding now (some true) 7
def tooEarly := proceeding ⟨30,6⟩ (some true) 7
def stop : Moment := ⟨41,0⟩
def later : Moment := ⟨42,1⟩
def cash (n : Nat) : Receipt Nat Nat := ⟨100,17,2,3,.money 7,41,n⟩
def paid (n : Nat) : Variation.File Nat Nat :=
  {normal with caseData := {normal.caseData with receipts := [cash n]}}

def result (f : Variation.File Nat Nat) (p : Proceedings Nat Nat) (t : Moment) :=
  (handle f p t).map fun v => v.map Report.action

def code : Except GuaranteeResponse.Issue (Option (Route Nat Nat)) → Nat
  | .error .beforeReceipt => 91
  | .error _ => 92
  | .ok none => 0
  | .ok (some (.ordinary .noBalance)) => 1
  | .ok (some (.ordinary _)) => 2
  | .ok (some (.suspended _ _)) => 3
  | .ok (some (.refuse _)) => 4
  | .ok (some (.unresolvedHold _)) => 5
  | .ok (some (.paymentTimeUncertain _)) => 6
  | .ok (some (.payAfterHold ⟨2,3,.perform ⟨.money 7,n⟩⟩)) => 100+n
  | _ => 93

def cost (p : Proceedings Nat Nat) (who : Nat) (cause : Option Bool) (amount : Nat) :=
  damages normal p {guarantee := 100,demand := 17,losses := [(91,⟨who,⟨34,1⟩,⟨35,1⟩,cause,some amount⟩)]} later


theorem counted : (paid 9).principalPaid later = .ok 9 ∧
    (paid 17).principalPaid later = .ok 17 ∧
    (paid 18).principalPaid later = .ok 18 := ⟨rfl,rfl,rfl⟩

theorem balances :
    normal.principalPaid now = .ok 0 ∧ result normal hold now = .ok (some (.suspended claim stop)) ∧
    result normal hold stop = .ok (some (.payAfterHold claim)) ∧
    result (paid 9) hold later = .ok (some (.payAfterHold ⟨2,3,.perform ⟨.money 7,8⟩⟩)) ∧
    result (paid 17) hold later = .ok (some (.ordinary .noBalance)) ∧
    result (paid 18) hold later = .ok (some (.ordinary .noBalance)) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def indemnity (who n : Nat) : Obligation Nat (Transfer Nat) := ⟨2,who,.perform ⟨.money 7,n⟩⟩

theorem costs :
    cost hold 3 (some true) 4 = .ok [] ∧
    cost (proceeding now (some false) 7) 3 (some true) 4 = .ok [indemnity 3 4] ∧
    cost (proceeding now (some false) 7) 0 (some true) 4 = .ok [] ∧
    cost (proceeding now (some false) 7) 1 (some true) 4 = .ok [indemnity 1 4] ∧
    cost (proceeding now (some false) 7) 3 none 4 = .error .causalLink ∧
    cost (proceeding now none 7) 3 (some true) 4 = .error .holdUnresolved :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookPauseCuts
