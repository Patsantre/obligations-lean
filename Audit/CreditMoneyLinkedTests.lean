import Audit.CreditMoneyLinked
import Audit.CreditMoneyVersionTests

namespace Obligations.Audit.CreditMoneyLinkedTests
open CreditMoneyLinked CreditMoneyVersions CreditMoneyTransitions CreditMoneyReplay
open BatchCounterExample (loan rent dir i1 i2)
open BatchCounterLater (vs v written accepted)
open BatchCounterCreditMix (f book final connected actual trace)
open BatchCounterAsOf BatchCounterClosed
open BatchSettlementTests (input)
open BatchCounterCreditJoint

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def ids : Bool → Discharge.Target String String
  | false => loan.target
  | true => rent.target

def partialBook := addRows book [written loan.target "1з" 8 100]

theorem snap : snapshot f dir [i1,i2] 8 = some partialBook := by
  have one : BatchCounterArchive.collect f dir [] 0 [i1] =
      some [written loan.target "1з" 8 100] := rfl
  change finalBook f dir [i1] = _
  rw [finalBook,one]
  rfl

theorem earlyLaw : BatchCounterCredit.law partialBook ⟨8,0⟩ [v] := by
  obtain ⟨_,b,h,ok⟩ := connected 8
  cases Option.some.inj (snap.symm.trans h)
  exact ok

def start : Version ids := ⟨partialBook,⟨⟨8,0⟩,[v],earlyLaw,
  fun
    | false => ⟨loan.target,_,_,375,0,rfl,rfl,rfl,rfl⟩
    | true => ⟨rent.target,_,_,500,0,rfl,rfl,rfl,rfl⟩,
  by intro i; cases i <;> rfl⟩⟩

def payment : Version ids := ⟨final,⟨⟨9,0⟩,vs,(connected 9).1,
  fun
    | false => CreditMoneyReplayTests.day9.rows ()
    | true => CreditMoneyVersionTests.later.frame.rows (),
  by intro i; cases i <;> rfl⟩⟩

def finish : Version ids := ⟨final,⟨⟨10,0⟩,vs,(connected 10).1,
  fun
    | false => CreditMoneyReplayTests.day10.rows ()
    | true => ⟨rent.target,_,_,350,0,rfl,rfl,rfl,rfl⟩,
  by intro i; cases i <;> rfl⟩⟩

def tail := [payment,finish]
theorem clock : Ordered start tail := ⟨rfl,rfl,trivial⟩

theorem inputs : ∀ z ∈ start::tail, view f dir [i1,i2] vs final z := by
  intro z h
  simp only [tail,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨rfl,rfl,.inr snap⟩
  · exact ⟨rfl,rfl,.inl rfl⟩
  exact ⟨rfl,rfl,.inl rfl⟩

theorem joined : reconciled f start tail ∧
    joint .designated start (due start.frame) tail (records tail) ∧
    ∃ r, joint .whole start (due start.frame) tail r := by
  obtain ⟨_,eq,bookRun,_,legal⟩ :=
    assemble f dir input _ _ _ trace accepted actual Bool ids start tail inputs clock
  exact ⟨eq,bookRun,(legal [false,true] (by intro i; cases i <;> simp)).mp rfl⟩

theorem offsets : total false start tail = 0 ∧ total true start tail = 150 ∧
    unused 500 false start tail = 0 ∧ unused 500 true start tail = 0 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem skippedEntry :
    ¬ view f dir [i1,i2] vs final CreditMoneyVersionTests.earlier := by
  intro h
  have bad : ([] : List (BatchCounterBands.Posting String)) = [v] := h.2.1
  contradiction

theorem rentUnit :
    ∃ p ∈ vs, 8 < p.row.day ∧ p.row.day ≤ 9 ∧
      ∃ m, CreditMoneyEvidence.onUnit rent.target 149 p m ∧
        CreditMoneyOrigin.origin f dir input [i1,i2] final.records p m := by
  have source := (assemble f dir input _ _ _ trace accepted actual Bool ids start tail inputs clock).1
  have yes : CreditMoneyEvidence.counted start payment true 149 = true := rfl
  exact ((CreditMoneyEvidence.exact f dir input _ _ accepted start payment
    (source _ (.head _)) (source _ (.tail _ (.head _))) true 149).mp yes).2.2

theorem boundary :
    CreditMoneyEvidence.counted start payment true 150 = false ∧
    CreditMoneyEvidence.counted payment finish true 149 = false := ⟨rfl,rfl⟩

open BatchHandoverTests (combined result)
open BatchTimelineTests (answer fresh)
open BatchTimingTests (standard)
open BatchLiabilityTests (seen)
open BatchFieldTests (one)

theorem oneHistory :
    ∃ base, BatchCounterJoint.joint f dir input [i1,i2] standard seen fresh one
      [answer,result] base vs final ∧ linked f dir input [i1,i2] vs final ∧
      joint .designated start (due start.frame) tail (records tail) := by
  obtain ⟨base,_,w,_⟩ := combined
  have rhs := BatchCounterBook.agree f dir input [i1,i2] _ base vs standard seen fresh one
    w (by simp) trace accepted
  have valid : BatchCounterSeries.domain f dir input [i1,i2] := ⟨rfl,by simp,vs,trace,accepted⟩
  obtain ⟨b,h⟩ := BatchCounterJoint.extend f dir input [i1,i2] standard seen fresh one
    valid _ _ _ rhs
  cases Option.some.inj (actual.symm.trans h.2.1)
  exact ⟨base,h,assemble _ _ _ _ _ _ trace accepted actual,joined.2.1⟩

end Obligations.Audit.CreditMoneyLinkedTests
