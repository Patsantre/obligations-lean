import Audit.TransferRunAmounts
import Audit.TransferRevisionTests

namespace Obligations.Audit.TransferRunTests
open TransferRevisionTests TransferContestTests TransferRun TransferReplay
open ClaimTransfer Priority
open Surety (Moment)
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def later (id : String) (slot n : Nat) : TransferDelta.Wire String :=
  {FormationTransferTests.wire id 10 "фонд" n with time := ⟨10,slot⟩}
def p := later "первая доплата" 3 1
def q := later "вторая доплата" 4 2
def r := later "после закрытия" 5 1

def ledger (n : Nat) : Case String :=
  {fileAt with contest := {fileAt.contest with
    evidence := [{evidence n with knownOn := closed}]
    original := [r,paidBank,q,TransferTraceTests.first,p,q]}}

def totals (k : Case String) (stop seen : Moment) :=
  (archive k stop seen).map (fun b =>
    (b.start.due,b.last.due,b.last.discharged,b.last.received,
      b.lines.map fun l => (l.wire.id,l.applied,l.unapplied,l.after.due)))

theorem branches :
    totals (ledger 0) closed closed = .ok (2,0,5,2,
      [(p.id,1,0,1),(q.id,1,1,0),(r.id,0,1,0)]) ∧
    totals (ledger 1) closed closed = .ok (1,0,5,1,
      [(p.id,1,0,0),(q.id,0,2,0),(r.id,0,1,0)]) ∧
    totals (ledger 2) closed closed = .ok (0,0,5,0,
      [(p.id,0,1,0),(q.id,0,2,0),(r.id,0,1,0)]) := ⟨rfl,rfl,rfl⟩

theorem dates :
    totals (ledger 1) r.time r.time = .error ⟨paid,some paidBank.id,.account .debtorEvidence⟩ ∧
    totals (ledger 1) paid closed = .ok (1,1,4,0,[]) ∧
    totals (ledger 0) p.time closed = .ok (2,1,4,1,[(p.id,1,0,1)]) ∧
    totals (ledger 1) r.time closed = totals (ledger 1) closed closed ∧
    totals (ledger 1) closed paid = .error ⟨paid,some paidBank.id,.chronology⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def appendWire (w : TransferDelta.Wire String) : Case String :=
  let k := ledger 1
  {k with contest := {k.contest with original := w :: k.contest.original}}

theorem badInput :
    totals (appendWire (later p.id 3 3)) closed closed = .error ⟨closed,none,.original .conflict⟩ ∧
    totals (appendWire (later "совпадение" 3 1)) closed closed =
      .error ⟨closed,none,.original .ambiguousOrder⟩ ∧
    totals {(ledger 1) with row := {paidBank with id := "подмена"}} closed closed =
      .error ⟨paid,some "подмена",.absent⟩ :=
  ⟨rfl,rfl,rfl⟩

def forged : Case String :=
  let k := ledger 2
  {k with row := protectedWire, contest := {k.contest with
    evidence := []
    original := [TransferTraceTests.first,protectedWire,p,q,r]}}

theorem rejectsPrejudged :
    totals forged closed closed = .error ⟨paid,some paidBank.id,.prejudged⟩ ∧
    totals (appendWire {protectedWire with time := r.time, id := "готовый вывод"}) p.time closed =
      totals (ledger 1) p.time closed ∧
    totals (appendWire {protectedWire with time := r.time, id := "готовый вывод"}) closed closed =
      .error ⟨paid,some paidBank.id,.prejudged⟩ := ⟨rfl,rfl,rfl⟩

end Obligations.Audit.TransferRunTests
