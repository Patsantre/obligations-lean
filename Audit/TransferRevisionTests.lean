import Audit.TransferRevision
import Audit.TransferContestTests

namespace Obligations.Audit.TransferRevisionTests
open TransferContestTests TransferReplay TransferArchive
open ClaimTransfer Priority FormationTests
open Surety (Moment)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def paid : Moment := ⟨10,0⟩
def decision : Moment := ⟨10,1⟩
def disclosed : Moment := ⟨10,2⟩
def closed : Moment := ⟨11,0⟩
def confirmed := {evidence 1 with knownOn := decision}
def notice := {knowledge "банк" .shouldHaveKnown with provedOn := disclosed}
def seller := knowledge sale.seller .knew
def fileAt : Case String :=
  ⟨{partialCase with facts := [seller,notice],evidence := [confirmed]},
    paidBank,⟨True,True,False⟩,.periodExpires⟩
def summary (k : Case String) (t : Moment) :=
  (record k t).combined.map fun o =>
    (o.split.share,o.split.discharged,o.risk.amountPaid,o.risk.assignorBears,o.risk.recipientBears)

theorem progression :
    summary fileAt ⟨9,3⟩ = .error .premature ∧
    summary fileAt paid = .error (.account .debtorEvidence) ∧
    (record fileAt paid).allocation = .ok (some ⟨grant,"банк",2,true,false⟩) ∧
    summary fileAt decision = .ok (1,4,2,true,false) ∧
    summary fileAt disclosed = .ok (1,4,2,true,true) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def lateKnowledge :=
  {fileAt with contest := {fileAt.contest with facts := [seller,{notice with fromTime := decision}]}}
def conflict := add fileAt [{evidence 2 with knownOn := closed}] []
def failure := {fileAt with contest := {fileAt.contest with through := ⟨9,0⟩}}
def extra := {fileAt with contest := {fileAt.contest with original :=
  [TransferTraceTests.first,paidBank,FormationTransferTests.wire "позже" 11 "фонд" 1]}}

theorem channels :
    summary lateKnowledge disclosed = .ok (1,4,2,true,false) ∧
    summary conflict closed = .error (.account .debtorEvidence) ∧
    (record conflict closed).allocation = .ok (some ⟨grant,"банк",2,true,true⟩) ∧
    summary failure closed = .error (.allocation .knowledge) ∧
    ((record failure closed).balance.map fun p => p.map (fun v => v.assigned)) = .ok (some 1) ∧
    summary extra closed = .ok (1,4,2,true,true) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem frozen : record conflict disclosed = record fileAt disclosed :=
  noHindsight fileAt disclosed [{evidence 2 with knownOn := closed}] [] (by
    intro f m
    simp at m
    subst f
    rfl) (by simp)

theorem substitution :
    let k := {fileAt with row := FormationTransferTests.wire "остаток" 10 "банк" 3}
    (record k closed).allocation = .error .receipt ∧
    summary k closed = .error (.allocation .receipt) := ⟨rfl,rfl⟩

end Obligations.Audit.TransferRevisionTests
