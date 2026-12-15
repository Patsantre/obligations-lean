import Audit.BatchCounterDailyTests
import Audit.BatchCounterCreditJoint

namespace Obligations.Audit.BatchCounterCreditTests
open BatchCounterExample (loan dir i1 i2)
open BatchCounterLater BatchCounterDailyTests
open BatchCounterClosed BatchCounterCredit BatchCounterCreditJoint
open PaymentCreditParts
open BatchSettlementTests (input)
open BatchTimelineTests (answer fresh)
open BatchTimingTests (standard)
open BatchLiabilityTests (seen)
open BatchFieldTests (one)
open BatchHandoverTests (result)

def cash (day lo hi : Nat) : Discharge.Record String String :=
  ⟨loan.target,"оплата",⟨day,0⟩,.part ⟨lo,hi⟩,.decided true ⟨day,0⟩,
    .performance (.decided true ⟨day,0⟩) (.decided true ⟨day,0⟩)⟩
def scenario (day lo hi : Nat) := addRows {book with records := [cash day lo hi]} rows
def credits (x : Discharge.Book String String) :=
  x.performanceCredits loan.target .whole ⟨9,0⟩ ⟨9,0⟩

set_option maxHeartbeats 800000
set_option maxRecDepth 8192

theorem connected : allCredits f dir [i1,i2] vs b := by
  obtain ⟨x,h⟩ := common
  exact consistent f dir input [i1,i2] vs b standard seen fresh one admissible [answer,result] x h

theorem completeOverlap :
    credits book = .ok [⟨⟨9,0⟩,50⟩] ∧ credits b = .ok [] ∧
    b.remaining loan.target ⟨9,0⟩ ⟨9,0⟩ = .ok 400 :=
  ⟨rfl,rfl,rfl⟩

theorem partialOverlap :
    credits (scenario 9 50 150) = .ok [⟨⟨9,0⟩,50⟩] ∧
    (scenario 9 50 150).remaining loan.target ⟨9,0⟩ ⟨9,0⟩ = .ok 350 ∧
    credits (scenario 9 100 200) = .ok [⟨⟨9,0⟩,100⟩] :=
  ⟨rfl,rfl,rfl⟩

theorem concurrent :
    credits (scenario 7 0 100) = .error .chronology ∧
    credits (scenario 7 100 200) = .ok [⟨⟨7,0⟩,100⟩] := ⟨rfl,rfl⟩

def amounts (x : Discharge.Book String String) :=
  (x.history loan.target ⟨9,0⟩ ⟨9,0⟩).map fun h =>
    let payments := paid h ⟨9,0⟩ ⟨9,0⟩
    let matched := BatchCounterBands.slices loan.target vs
    let n := h.schedule.units
    (CoverageMultiplicity.net n payments,JournalDelta.priorOverlap n matched payments,
     elsewhere n (rest h ⟨9,0⟩ ⟨9,0⟩) matched payments)

theorem attribution :
    amounts b = .ok (50,50,0) ∧ amounts (scenario 9 50 150) = .ok (100,50,0) ∧
    amounts (scenario 9 100 200) = .ok (100,0,0) := ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BatchCounterCreditTests
