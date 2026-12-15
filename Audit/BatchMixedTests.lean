import Audit.BatchTimelineTests

namespace Obligations.Audit.BatchMixedTests
open Consistency Composition BatchTimeline BatchPayments BatchTimelineTests
open BatchSettlementTests (input start pay)
open BatchLiabilityTests (notices seen query terms)
open BatchFieldTests (archive one)

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem stale : ((revised.bindAccount terms).bind fun a => a.accrued seen seen) = .error .scope := by rfl

theorem precise : assessed.exact.quote ⟨100,1,by decide,by decide⟩ .exact = .ok 180 := by rfl

theorem exact_unit :
    ((revised.bindAccount ((BatchScheduleArchive.archive archive updated).terms terms.ref)).bind
      fun a => a.accrued seen seen) = .error .rounding := by rfl

theorem reconciled : ∃ x, Witness (BatchChronology.model fresh one seen [middle]) input ([answer],x) ∧
    x.1.ledger.applied "А" = 300 ∧ x.1.ledger.applied "Б" = 100 ∧
    (x.1.views ()).1 = 0 ∧ (x.1.views ()).2.interest = .ok 2 ∧
    (x.1.views ()).2.damages = .ok 18 := by
  have eval : Setoff.evaluate updated notices seen = .ok last := rfl
  obtain ⟨raw,plan,steps⟩ := (Setoff.evaluate_iff_steps ..).mp eval
  have run : replay notices start [middle] = some [answer] := by
    simp [replay,first_run]
  have ok : (BatchFields.model (BatchIdentityFields.queries fresh one) seen).admissible
      (BatchChronology.finalCase [middle] input [answer]) := by
    apply (BatchParagraphs.admissible ..).mpr
    exact ⟨rfl,raw,last,plan,steps,fun _ =>
      ⟨⟨0,totals.2.2⟩,info,⟨rfl,revised,posted,rfl⟩,valid⟩⟩
  obtain ⟨x,w⟩ := BatchScheduleArchive.integrated rounded one seen [middle] input [answer] rfl run ok
  have base := ((BatchChronology.exact fresh one seen [middle] input [answer] x).mp w).2.2
  have j := ((BatchParagraphs.exact ..).mp ((BatchFields.exact ..).mp base).1).1
  have eq : x.1.ledger = last := Except.ok.inj (j.1.symm.trans eval)
  obtain ⟨v,h,law⟩ := DefaultInterestConsistency.interest_realizable
    ⟨info,seen,seen,()⟩ valid
  have ans : BatchLiability.answers last seen request (x.1.views ()) := by
    rw [← eq]
    exact j.2.2 ()
  have same := BatchLiability.unique last seen request _ (0,v) ans
    ⟨totals.2.2,info,⟨rfl,revised,posted,rfl⟩,valid,h,law⟩
  refine ⟨x,w,?_⟩
  rw [eq,same,h.1]
  refine ⟨totals.1,totals.2.1,rfl,?_⟩
  change Except.ok (ε := Damages.DefaultInterest.Issue String) (assessed.amount-0-(0-(20-assessed.amount))) =
    .ok 2 ∧ Except.ok (ε := Damages.DefaultInterest.Issue String)
    (20-assessed.amount-0-(0-assessed.amount)) = .ok 18
  rw [charges]
  exact ⟨rfl,rfl⟩

def later : Event String := ⟨⟨6,24⟩,pay (.atPayment .second) 1200⟩
def secondAnswer := BatchSettlementTests.line 0 1000 0 0 200

theorem two_payments :
    replay notices start [middle,later] = some [answer,secondAnswer] := by
  simp only [replay,first_run]
  rfl

def tied : Event String := {middle with stamp := ⟨5,0⟩}

theorem ambiguous : Setoff.evaluate (write start tied answer) notices tied.stamp =
    .error .chronology ∧ applyOne notices start tied = none := by
  exact ⟨rfl,rfl⟩

end Obligations.Audit.BatchMixedTests
