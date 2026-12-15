import Audit.BookOrderUnitJoint
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices
open ChargeTests BookSanctionTests
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def firstBid : Offer String :=
  ⟨OrderAudit.raw.debt,200,800,⟨"уступка","Ц",⟨5,1⟩⟩⟩
def thirdBid (t : Moment) : Offer String :=
  ⟨OrderAudit.raw.debt,700,900,⟨"В","Л",t⟩⟩
def also (t : Moment) := [thirdBid t]
def volumeTest (t : Moment) (x : Offer String) :=
  acquired [firstBid,thirdBid t] firstBid.debt x.title ⟨0,1000⟩

theorem two_awards :
    volumeTest ⟨5,3⟩ firstBid = 600 ∧ volumeTest ⟨5,3⟩ (thirdBid ⟨5,3⟩) = 100 ∧
    volumeTest ⟨5,0⟩ firstBid = 500 ∧ volumeTest ⟨5,0⟩ (thirdBid ⟨5,0⟩) = 200 ∧
    verify [firstBid,thirdBid ⟨5,1⟩] [] (fun _ => 1000) = false := by decide

variable (delta : Observed)
local notation "J" => Archive.journal (eventFile policy delta true true)

def inspect (t : Moment) (n : Nat) :=
  auditUnits J (receipts true) one [()] (fun _ => enteredIV)
    (fun _ => Rival.proofAt n) (fun _ => Rival.report n) (fun _ => continued)
    (fun _ => "доля 600") (fun _ => 200) (also t) (fun _ => 1000)

theorem later_iff (n : Nat) : inspect delta ⟨5,3⟩ n = some true ↔ n = 150 := by
  have eq (b : Option Bool) (x : Bool) :
      b.map (fun p => p && x) = some true ↔ b = some true ∧ x = true := by
    cases b <;> simp
  rw [inspect,auditUnits,eq,Rival.common_credit]
  exact ⟨And.left,fun h => by subst n; exact ⟨rfl,rfl⟩⟩

example : inspect delta ⟨5,0⟩ 150 = some false ∧ inspect delta ⟨5,1⟩ 150 = some false :=
  ⟨by rfl,by rfl⟩

end Slices
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
