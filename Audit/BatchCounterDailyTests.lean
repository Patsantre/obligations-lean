import Audit.BatchCounterJoint
import Audit.BatchCounterOverlap
namespace Obligations.Audit.BatchCounterDailyTests
open BatchCounterExample (loan rent dir i1 i2)
open BatchCounterLater BatchCounterDaily BatchCounterClosed
open BatchHandoverTests (combined result)
open BatchSettlementTests (input)
open BatchTimelineTests (answer fresh)
open BatchTimingTests (standard)
open BatchLiabilityTests (seen)
open BatchFieldTests (one)
def b := addRows book rows
def atDay (day : Nat) (k : BatchPayments.Debt String) :=
  b.remaining k ⟨day,0⟩ ⟨day,0⟩

set_option maxHeartbeats 500000
set_option maxRecDepth 8192
open BatchCounterAsOf

theorem common : ∃ x, BatchCounterJoint.joint f dir input [i1,i2] standard seen fresh one
    [answer,result] x vs b := by
  obtain ⟨x,_,w,_⟩ := combined
  have base := BatchCounterBook.agree f dir input [i1,i2] _ x vs standard seen fresh one
    w admissible.2.1 trace accepted
  obtain ⟨c,h⟩ := BatchCounterJoint.extend f dir input [i1,i2] standard seen fresh one
    admissible _ _ _ base
  have same := h.2.1
  rw [finalBook,collected] at same
  cases same
  exact ⟨x,h⟩

theorem unknown :
    atDay 7 loan.target = .error (.factNeeded "зачёт/2/1з/0") ∧
    atDay 8 rent.target = .error (.factNeeded "зачёт/2/2з/0") ∧
    atDay 8 loan.target = .ok 400 ∧ atDay 9 rent.target = .ok 350 :=
  ⟨rfl,rfl,rfl,rfl⟩

def firstOnly := addRows book [written loan.target "1з" 8 100]
theorem books :
    snapshot f dir [i1,i2] 7 = some book ∧
    snapshot f dir [i1,i2] 8 = some firstOnly ∧
    snapshot f dir [i1,i2] 9 = some b := by
  refine ⟨rfl,?_,?_⟩
  · have oneRow : BatchCounterArchive.collect f dir [] 0 [i1] =
        some [written loan.target "1з" 8 100] := rfl
    change finalBook f dir [i1] = _
    rw [finalBook,oneRow]
    rfl
  change finalBook f dir [i1,i2] = _
  rw [finalBook,collected]
  rfl

noncomputable def observed (day : Nat) (k : BatchPayments.Debt String) :=
  (snapshot f dir [i1,i2] day).map (fun c => c.remaining k ⟨day,0⟩ ⟨day,0⟩)

theorem dated :
    observed 7 loan.target = some (.ok 500) ∧ observed 7 rent.target = some (.ok 500) ∧
    observed 8 loan.target = some (.ok 400) ∧ observed 8 rent.target = some (.ok 500) ∧
    observed 9 loan.target = some (.ok 400) ∧ observed 9 rent.target = some (.ok 350) := by
  simp only [observed,books.1,books.2.1,books.2.2]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BatchCounterDailyTests
