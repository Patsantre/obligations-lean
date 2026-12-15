import Audit.TransferContinuationProof
import Audit.TransferRunTests

namespace Obligations.Audit.TransferContinuationTests
open TransferContinuation TransferRunTests TransferRevisionTests TransferContestTests
open ClaimTransfer FormationTests
open Surety (Moment)
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def part : Plan String :=
  {proposal := {id := "доля",move := ⟨"цена",sale.buyer,"фонд","А",decision⟩,
                route := .agreement true true}
   scope := {principal := .amount 1}}

def resale (who : String) : Plan String :=
  {part with subsequent := [⟨{id := "следующая",move := ⟨"цена",sale.buyer,"А",who,disclosed⟩,
                               route := .agreement true true},none⟩]}

def acquired : TransferDelta.Wire String :=
  {p with event := .payAllocated ⟨sale.buyer,"Б","RUB",1,false⟩ 0}
def kept : TransferDelta.Wire String :=
  {q with event := .payAllocated ⟨sale.buyer,"фонд","RUB",1,false⟩ 1}

def sample (n : Nat) (ws : List (TransferDelta.Wire String)) :=
  let k := ledger n
  {k with contest := {k.contest with original := paidBank :: TransferTraceTests.first :: ws}}

def readAt (n : Nat) (stop : Moment) (deal : Plan String) :=
  inspect (sample n [kept,acquired,kept]) paid stop closed deal

theorem steps :
    readAt 0 decision (resale "Б") = .ok ⟨"фонд","А",1,1,3,0⟩ ∧
    readAt 0 disclosed (resale "Б") = .ok ⟨"фонд","Б",1,1,3,0⟩ ∧
    readAt 0 p.time (resale "Б") = .ok ⟨"фонд","Б",1,0,4,0⟩ ∧
    readAt 0 closed (resale "Б") = .ok ⟨"фонд","Б",0,0,5,0⟩ :=
  by refine ⟨?_,?_,?_,?_⟩ <;> rfl

theorem exhausted : readAt 2 decision part = .ok ⟨"фонд","фонд",0,0,5,0⟩ := by rfl

theorem alternatives :
    readAt 1 decision part = .ok ⟨"фонд","А",0,1,4,0⟩ ∧
    readAt 0 disclosed (resale sale.buyer) = .ok ⟨"фонд",sale.buyer,1,0,3,1⟩ ∧
    inspect (sample 0 [{kept with id := TransferTraceTests.first.id}]) paid closed closed part =
      .error (.ledger .conflict) ∧
    inspect (sample 0 [kept]) decision closed closed part =
      .error (.succession .chronology) :=
  by refine ⟨?_,?_,?_,?_⟩ <;> rfl

def contested (known : Moment) :=
  let k := sample 0 [acquired]
  {k with contest := {k.contest with evidence :=
    {evidence 1 with receipt := acquired.id, knownOn := known} :: k.contest.evidence}}

theorem furtherDispute :
    inspect (contested closed) paid closed closed (resale "Б") = .error .disputed ∧
    inspect (contested closed) paid disclosed closed (resale "Б") = .ok ⟨"фонд","Б",1,1,3,0⟩ ∧
    inspect (contested ⟨12,0⟩) paid closed closed (resale "Б") = .ok ⟨"фонд","Б",1,0,4,0⟩ := by
  refine ⟨?_,?_,?_⟩ <;> rfl

end Obligations.Audit.TransferContinuationTests
