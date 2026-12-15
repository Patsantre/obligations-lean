import Audit.BookOrderUnitTests
import Audit.BookOrderUnitUnpaid
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices
open ChargeTests BookSanctionTests
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def posted (early : Bool) (start : Nat) : Settlements := fun _ =>
  [⟨⟨5,1⟩,early,⟨0,200⟩⟩,⟨⟨5,2⟩,false,⟨200,300⟩⟩,
    ⟨⟨6,2⟩,false,⟨start,start+150⟩⟩]

variable (delta : Observed) (f : Policy String)
local notation "J" => Archive.journal (eventFile policy delta true true)
local notation "DS" => sample delta true true
local notation "EX" => also (Moment.mk 5 3)

def run (n : Nat) (paid : Settlements) :=
  close J (receipts true) one [()] (fun _ => enteredIV)
    (fun _ => Rival.proofAt n) (fun _ => Rival.report n) (fun _ => continued)
    (fun _ => "доля 600") (fun _ => 200) EX (fun _ => 1000) paid

theorem credit (n : Nat) : run delta n (posted true 300) = some true ↔ n = 150 := by
  have eq (b : Option Bool) (x : Bool) :
      b.map (fun p => p && x) = some true ↔ b = some true ∧ x = true := by
    cases b <;> simp
  rw [run,close,eq,checkLedger,eq]
  constructor
  · exact fun h => (later_iff delta n).mp h.1.1
  intro e
  subst n
  exact ⟨⟨(later_iff delta 150).mpr rfl,rfl⟩,rfl⟩

theorem realized105 :
    matchesLedger DS f one [()] (fun _ => enteredIV)
      (fun _ => Rival.proofAt 150) (fun _ => Rival.report 150) (fun _ => continued)
      (fun _ => "доля 600") (fun _ => 200) EX (fun _ => 1000) (posted true 300) := by
  exact ((close105 DS f one [()] (fun _ => enteredIV)
    (fun _ => Rival.proofAt 150) (fun _ => Rival.report 150) (fun _ => continued)
    (fun _ => "доля 600") (fun _ => 200) EX (fun _ => 1000) (posted true 300)
    (sample_filed delta true true f) (by intro i; cases i; simp)
    (by intro i; cases i; rfl) (Rival.aligned_example delta f)).mp
      ((credit delta 150).mpr rfl)).1

end Slices
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
