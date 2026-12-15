import Audit.GuaranteeFindingProof
import Audit.PaymentKnowledgeTests

namespace Obligations.Audit.GuaranteeFindingTests
open Consistency Composition GuaranteeFindings RevisedBalances SettlementPaths SettlementSeries
open PaymentKnowledgeTests (date doc)
open PaymentKnowledge (paid)
open RegistryEvidence (Notice)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def terms (_ : Unit) : Terms := ⟨100,0,0,some 60,10⟩
def fact (day seen : Nat) (intent : Bool) : Notice (Finding Unit) :=
  ⟨⟨seen,0⟩,⟨(),⟨day,0⟩,intent⟩⟩
def archive := [fact 4 9 false]
def cash := [doc 6 6 1 60]
def early := date 7 7
def late := date 7 9

def snapshot (docs : RegistryEvidence.File (Finding Unit)) (high : Bool) (s : Date) :=
  let v := endpoint high (basisAt terms docs () s)
  let row := ledger v (paid cash s ())
  (row .opening,row .credited,row .closing,row .excess)

theorem reevaluated :
    snapshot archive true early = (some 90,some 60,some 30,some 0) ∧
    snapshot archive true late = (some 50,some 50,some 0,some 10) ∧
    snapshot [fact 4 9 true] false early = (some 50,some 50,some 0,some 10) ∧
    snapshot [fact 4 9 true] false late = (some 90,some 60,some 30,some 0) ∧
    snapshot [fact 8 9 false] true late = snapshot [] true late ∧
    snapshot (fact 4 10 false :: archive) true (date 7 10) = snapshot archive true late ∧
    PaymentKnowledge.extra cash early late () = 0 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def run (docs : RegistryEvidence.File (Finding Unit)) (ch : BasisRecord → Option Nat) (s : Date) :=
  assess terms docs [] cash (fun _ => ch) s [()]

theorem diagnoses :
    run archive (endpoint true) late = .realized ∧
    run archive (fun _ => some 90) early = .realized ∧
    run archive (fun _ => some 90) late = .incompatible ∧
    run archive (fun _ => some 50) late = .realized ∧
    run (fact 4 10 true :: archive) (endpoint true) late = .realized ∧
    run (fact 4 10 true :: archive) (endpoint true) (date 7 10) = .invalid ∧
    run (archive ++ [fact 4 10 true]) (endpoint true) (date 7 10) = .invalid ∧
    run (fact 4 10 false :: archive) (endpoint true) (date 7 10) = .realized :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem simultaneous :
    ∃ out, Witness (GuaranteeFindings.model terms archive [] cash (fun _ => endpoint true)) late out ∧
      (out () early).1 .closing = some 30 ∧ (out () late).1 .excess = some 10 := by
  obtain ⟨_,out,w⟩ := (assess_iff terms archive [] cash (fun _ => endpoint true) late [()]
    (by intro i; cases i; decide)).2.2.mp diagnoses.1
  refine ⟨out,w,?_⟩
  have eq := RevisedBalances.determined [] cash (basisAt terms archive)
    (fun _ => endpoint true) late out w ()
  rw [eq early ⟨⟨rfl,rfl⟩,rfl⟩,eq late (PaymentKnowledge.self _ rfl)]
  exact ⟨rfl,rfl⟩

end Obligations.Audit.GuaranteeFindingTests
