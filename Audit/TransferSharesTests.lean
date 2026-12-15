import Audit.TransferSharesProof
import Audit.TransferContinuationTests

namespace Obligations.Audit.TransferSharesTests
open TransferShares TransferContinuationTests TransferRevisionTests TransferContestTests
open TransferRunTests ClaimTransfer
open Surety (Moment)
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def bank := {paidBank with time := decision,id := "банк-2"}
def lastBank := {paidBank with time := disclosed,id := "банк-3"}
def dispute (n : Nat) (ws : List (TransferDelta.Wire String)) :=
  let k := sample 0 (bank::ws)
  {k with contest := {k.contest with evidence :=
    [{evidence 0 with knownOn := paid},{evidence n with receipt := bank.id,knownOn := disclosed}]}}
def pick (x : Option Nat) : Allocation := fun id => if id = bank.id then x else none
def view (k : TransferReplay.Case String) (x : Option Nat) (t : Moment) :=
  (assess k closed (pick x) t (resale "Б")).map fun a =>
    (a.result.holder,a.result.retained,a.result.acquired,a.result.performance,a.disputed)
def twice :=
  TransferArchive.add (dispute 1 [lastBank,bank])
    [{evidence 1 with receipt := lastBank.id,knownOn := closed}] []

def one (x : Nat) : EntryResult := ⟨bank.id,2,1,x,1-x⟩

theorem options :
    view (dispute 1 []) none decision = .error (.ambiguous bank.id 0 1) ∧
    view (dispute 1 []) (some 2) decision = .error (.outside bank.id 0 1 2) ∧
    view (dispute 1 []) (some 0) decision = .ok ("А",1,0,4,[one 0]) ∧
    view (dispute 1 []) (some 1) decision = .ok ("А",0,1,4,[one 1]) := by
  refine ⟨?_,?_,?_,?_⟩ <;> rfl

theorem subsequent :
    view (dispute 1 [acquired]) (some 0) closed = .ok ("А",1,0,4,[one 0]) ∧
    view (dispute 1 [acquired]) (some 1) closed = .ok ("Б",0,0,5,[one 1]) ∧
    view (dispute 2 []) none decision = .ok ("А",0,0,5,[⟨bank.id,2,2,1,1⟩]) ∧
    view (dispute 0 []) none closed = .ok ("Б",1,1,3,[⟨bank.id,2,0,0,0⟩]) := by
  refine ⟨?_,?_,?_,?_⟩ <;> rfl

theorem repeated :
    view twice (some 0) closed = .ok ("А",0,0,5,[one 0,⟨lastBank.id,2,1,1,0⟩]) ∧
    view twice (some 1) closed = .ok ("Б",0,0,5,[one 1,⟨lastBank.id,2,1,0,1⟩]) := by
  refine ⟨?_,?_⟩ <;> rfl

def conflictAt (time : Moment) :=
  TransferArchive.add (dispute 1 []) [{evidence 2 with receipt := bank.id, knownOn := time}] []

theorem documents :
    view (conflictAt closed) (some 0) closed = .error (.evidence bank.id) ∧
    view (conflictAt ⟨12,0⟩) (some 0) closed = .ok ("А",1,0,4,[one 0]) ∧
    view (sample 0 [bank]) (some 0) closed = .error (.evidence bank.id) ∧
    view (dispute 3 []) (some 1) closed = .error (.evidence bank.id) := by
  refine ⟨?_,?_,?_,?_⟩ <;> rfl

def specified (own : Nat) :=
  let v : TransferDelta.Wire String :=
    {bank with event := .payAllocated ⟨FormationTests.sale.buyer,"банк","RUB",2,false⟩ own}
  let k := dispute 1 []
  {k with contest := {k.contest with original := [v,paidBank,TransferTraceTests.first]}}

theorem earmarked :
    view (specified 0) none decision = .ok ("А",1,0,4,[one 0]) ∧
    view (specified 2) none decision = .ok ("А",0,1,4,[one 1]) ∧
    view (specified 1) none decision = .error (.ambiguous bank.id 0 1) ∧
    view (specified 0) (some 1) decision = .error (.outside bank.id 0 0 1) ∧
    view (specified 3) none decision = .error (.evidence bank.id) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rfl

end Obligations.Audit.TransferSharesTests
