import Audit.TransferMultiJoint
import Audit.TransferContinuationTests

namespace Obligations.Audit.TransferMultiTests
open TransferMulti TransferRun TransferReplay TransferRevisionTests TransferContestTests
open TransferContinuationTests ClaimTransfer
open FormationTests (sale)
open Surety (Moment)
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def second := {paidBank with time := decision, id := "банк-2"}
def third := {paidBank with time := disclosed, id := "банк-3"}
def split := {part with proposal := {part.proposal with
  move := ⟨"цена",sale.buyer,"фонд","А",⟨10,3⟩⟩}}
def immediate : TransferDelta.Wire String := {acquired with event := .payAllocated ⟨sale.buyer,"А","RUB",1,false⟩ 0}
def before : Moment := ⟨10,5⟩
def data (n : Nat) : Case String :=
  {fileAt with contest := {fileAt.contest with
    original := [third,immediate,second,paidBank,TransferTraceTests.first,second]
    evidence := [{evidence 0 with knownOn := paid},
      {evidence 1 with receipt := second.id, knownOn := before},
      {evidence n with receipt := third.id, knownOn := closed}]
    facts := [seller,{notice with fromTime := decision}]}}
def view (k : Case String) (stop seen : Moment) :=
  (evaluate k stop seen split).map fun pair =>
    let (b,r) := pair
    (b.start.due,b.lines.map (fun (l : Line String) => (l.wire.id,l.applied,l.after.due)),r.retained,r.acquired,r.performance)

theorem stages :
    view (data 0) decision before = .ok (2,[(second.id,1,1)],0,1,4) ∧
    view (data 0) before before =
      .error (.book ⟨disclosed,some third.id,.account .debtorEvidence⟩) ∧
    view (data 0) closed closed = .ok (2,[(second.id,1,1),(third.id,0,1)],0,0,5) ∧
    view (data 2) closed closed = .ok (2,[(second.id,1,1),(third.id,1,0)],0,0,5) := by
  refine ⟨?_,?_,?_,?_⟩ <;> rfl

def assessment (v : TransferDelta.Wire String) :=
  (TransferArchive.record (file (data 0) v) closed).combined.map fun o =>
    (o.split.share,o.risk.amountPaid,o.risk.recipientBears)

theorem awareness :
    assessment paidBank = .ok (2,2,false) ∧ assessment second = .ok (1,2,true) ∧
    assessment third = .ok (1,2,true) := by
  refine ⟨?_,?_,?_⟩ <;> rfl

def extraFinding (n : Nat) :=
  TransferArchive.add (data 0) [{evidence n with receipt := second.id, knownOn := closed}] []

theorem conflicting :
    view (extraFinding 2) closed closed =
      .error (.book ⟨decision,some second.id,.account .debtorEvidence⟩) ∧
    view (extraFinding 1) closed closed = view (data 0) closed closed := by
  refine ⟨?_,?_⟩ <;> rfl

def atMove :=
  TransferArchive.add (data 0) [{evidence 1 with receipt := immediate.id, knownOn := closed}] []

def mistaken :=
  let direct : TransferDelta.Wire String :=
    {second with event := .pay ⟨sale.buyer,"фонд","RUB",1,false⟩}
  let k := data 0
  {k with contest := {k.contest with original :=
    [direct,immediate,third,paidBank,TransferTraceTests.first]}}

theorem boundary :
    cutoff (data 0) closed split = disclosed ∧
    view atMove closed closed = .error (.next .disputed) ∧
    view mistaken closed closed = .error (.unmatched second.id) := by
  refine ⟨?_,?_,?_⟩ <;> rfl

end Obligations.Audit.TransferMultiTests
