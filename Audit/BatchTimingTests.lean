import Audit.BatchTiming
import Audit.BatchWireTests

namespace Obligations.Audit.BatchTimingTests
open Consistency Composition Discharge PaymentAllocation BatchPayments BatchTimeline
open BatchWires BatchCalendar BatchTiming BatchSettlement
open BatchWireTests (register docs between)
open BatchLiabilityTests (seen notices)
open BatchFieldTests (one archive)
open BatchTimelineTests (fresh answer)
open BatchSettlementTests (input)

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def normal : Terms := ⟨⟨0,1,by decide⟩,0,by decide,.ordinary none⟩
def standard : BatchTiming.Source String := ⟨⟨{},fun _ => normal⟩,fun _ => False⟩

theorem existing : ∃ x,
    Witness (BatchTiming.model standard fresh one seen .sarbash (register between) docs) input ([answer],x) ∧
    (x.1.views ()).2.interest = .ok 2 ∧ ¬ entire standard between "операция" := by
  obtain ⟨x,w,_,i,_⟩ := BatchWireTests.primary
  refine ⟨x,(BatchTiming.exact ..).mpr ⟨w,?_⟩,i,fun h => h.1⟩
  intro n k d hit
  change [("операция",4)].get? n = some (k,d) at hit
  cases n with
  | succ n => simp at hit
  | zero =>
    cases Option.some.inj hit
    exact ⟨⟨rfl,rfl,rfl⟩,
      ⟨BatchLiabilityTests.duty "поставка" BatchLiabilityTests.price,rfl,rfl,rfl⟩,
      ⟨BatchSettlementTests.extra,rfl,rfl,rfl⟩,by decide⟩

def lateTerms : Terms := ⟨⟨2,1,by decide⟩,0,by decide,.betweenBusinesses none⟩
def terms (k : BatchPayments.Debt String) :=
  if k.contract = "подряд" then lateTerms else normal
def calendar : BatchTiming.Source String := ⟨⟨⟨[3,4]⟩,terms⟩,fun _ => True⟩
def sales : Sales String String Unit :=
  ⟨"К","Д",⟨"подряд",(),10,5,.unsecured⟩,⟨"поставка",(),10,1,.unsecured⟩,by decide⟩
def transfer : Transfer String :=
  ⟨sales,sales.opening,"цена","цена",⟨"Д","К","офис",some 1,some 2⟩,fun _ => "адрес",1000,15⟩
def first := event transfer 1
def paid := BatchSettlementTests.line 1000 0 0 1000 0
def price : Security.Installments String String :=
  ⟨"цена","Д","К",0,1000,[⟨5,1000⟩],by decide,[]⟩
def later : Duty String String :=
  ⟨{schedule := Delay.Schedule.ofInstallments "подряд" "просрочка" price 6 seen},true⟩
def start := {BatchLiabilityTests.book with duties := later :: BatchLiabilityTests.book.duties}
def file : Assessment (BatchParagraphs.Input String) Unit := ⟨(start,notices),seen,seen,()⟩

theorem dates : linked calendar transfer 1 start := by
  exact ⟨⟨rfl,rfl,rfl⟩,⟨later,rfl,rfl,rfl⟩,
    ⟨BatchLiabilityTests.duty "поставка" BatchLiabilityTests.price,rfl,rfl,rfl⟩,by decide⟩

private def get {α ε : Type} (x : Except ε α)
    (_h : (match x with | .ok _ => true | .error _ => false) = true) : α :=
  match x with
  | .ok a => a
  | .error _ => False.elim (by contradiction)

noncomputable def initial := get (Setoff.evaluate start notices first.stamp) rfl
def updated := write start first paid
noncomputable def finalLedger := get (Setoff.evaluate updated notices seen) rfl
theorem run : replay notices start [first] = some [paid] := by rfl
theorem eval : Setoff.evaluate updated notices seen = .ok finalLedger := rfl
theorem read : finalLedger.book.remaining BatchLiabilityTests.query.key seen seen = .ok 500 := rfl
theorem history : finalLedger.book.history BatchLiabilityTests.query.key seen seen =
    .ok BatchLiabilityTests.history := rfl

theorem aligned : BatchWireAgreement.matchesOpening transfer 1 notices start := by
  intro l ok
  have eq : l = initial := Except.ok.inj (ok.symm.trans (show Setoff.evaluate start notices first.stamp = .ok initial from rfl))
  subst l
  exact ⟨rfl,rfl⟩

def settled := BatchTiming.model calendar archive one seen .sarbash (register transfer) docs

theorem admissible : settled.admissible file := by
  obtain ⟨raw,plan,steps⟩ := (Setoff.evaluate_iff_steps ..).mp eval
  have final : (BatchFields.model (BatchIdentityFields.queries archive one) seen).admissible
      (BatchChronology.finalCase [first] file [paid]) := by
    apply (BatchParagraphs.admissible ..).mpr
    exact ⟨rfl,raw,finalLedger,plan,steps,fun _ =>
      ⟨⟨500,read⟩,BatchLiabilityTests.details,
        ⟨rfl,BatchLiabilityTests.history,history,rfl⟩,BatchLiabilityTests.admissible⟩⟩
  refine ⟨⟨⟨?_,[paid],run,final⟩,?_,?_⟩,?_⟩
  · exact (show ordered seen [first] from rfl)
  · intro k _
    exact (by decide : WireConsistency.legalDay transfer.wire .sarbash ≠ none)
  · intro xs _path n k d hit
    change [("операция",1)].get? n = some (k,d) at hit
    cases n with
    | succ n => simp at hit
    | zero =>
      cases Option.some.inj hit
      exact aligned
  · intro n k d hit
    change [("операция",1)].get? n = some (k,d) at hit
    cases n with
    | succ n => simp at hit
    | zero =>
      cases Option.some.inj hit
      exact dates

theorem accepted_early :
    (window calendar.toCalendarBook first.payment.first).last = 5 ∧
    ∃ x, Witness settled file ([paid],x) ∧
      Witness EarlyPerformanceConsistency.early
        (offer calendar.toCalendarBook first.payment.first 1) ⟨.earlyWithoutRight,false,false⟩ ∧
      x.1.ledger.book.remaining first.payment.first seen seen = .ok 0 ∧
      (x.1.views ()).1 = 500 := by
  obtain ⟨⟨rs,x⟩,w⟩ := BatchTiming.realizable calendar archive one seen .sarbash (register transfer) docs file admissible
  have old := ((BatchTiming.exact ..).mp w).1
  have chronology := ((BatchWireRegistry.exact ..).mp old).1
  have path : replay notices start [first] = some rs := ((BatchChronology.exact ..).mp chronology).2.1
  have same := Option.some.inj (path.symm.trans run)
  subst rs
  obtain ⟨r,_index,report⟩ := w.1.2.2 0 "операция" 1 rfl
  have full : entire calendar transfer "операция" := ⟨trivial,by decide,rfl⟩
  have base := ((BatchChronology.exact ..).mp chronology).2.2
  have eq : x.1.ledger = finalLedger := Except.ok.inj (base.1.1.1.1.symm.trans eval)
  have balance : x.1.ledger.book.remaining BatchLiabilityTests.query.key seen seen =
      .ok (x.1.views ()).1 := (base.1.1.1.2 ()).1
  rw [eq] at balance
  refine ⟨rfl,x,w,(report.2.2 full).1,?_,Except.ok.inj (balance.symm.trans read)⟩
  rw [eq]
  rfl

def unadjusted : BatchTiming.Source String := ⟨⟨{},terms⟩,fun _ => True⟩

theorem wrong_deadline :
    ¬ ∃ x, Witness (BatchTiming.model unadjusted archive one seen .sarbash (register transfer) docs) file x := by
  rintro ⟨x,w⟩
  have check := w.1.2.1 0 "операция" 1 rfl
  have impossible : (5 : Nat) = 3 := (PaymentAllocation.PairTiming.dated.inj check.1.1).1
  exact (by decide : (5 : Nat) ≠ 3) impossible

end Obligations.Audit.BatchTimingTests
