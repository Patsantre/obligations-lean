import Audit.BookFindingArchive
import Audit.BookPauseLetters
namespace Obligations.Audit.BookDoubt
open IndependentGuarantee IndependentGuarantee.GuaranteeResponse
open Surety (Moment)
open BookAnnex (file doc Ground Cause reason cost)
open BookUnified (ledger105 burden)
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

def start := BookBank.start ledger105
def resume := BookBank.resume ledger105
def debt := BookBank.bankRight ledger105
def doubt : Suspicion String := .unreliableAnnex 0 0
def act (known : Option Moment) (proof : Option Bool) : Hold String :=
  ⟨start,.until resume,[⟨doubt,known,proof⟩],none,none⟩
def early := some (Moment.mk 13 1)
def late := some (Moment.mk 13 3)
def plan (known : Option Moment) (proof : Option Bool) :=
  BookPause.proc (act known proof)
def route (known : Option Moment) (proof : Option Bool) (t : Moment) :=
  (handle file (plan known proof) t).map fun r => r.map (·.action)

theorem pause : route early (some true) start = .ok (some (.suspended debt resume)) := by rfl
theorem pay : route early (some true) resume = .ok (some (.payAfterHold debt)) := by rfl
theorem paid : route early (some true) ⟨14,2⟩ = .ok (some (.ordinary .noBalance)) := by rfl
theorem tooLate : route late (some true) start =
    .ok (some (.ordinary (.underReview debt))) := by rfl
theorem openQuestion : route early none start = .ok (some (.unresolvedHold debt)) := by rfl

end Obligations.Audit.BookDoubt
