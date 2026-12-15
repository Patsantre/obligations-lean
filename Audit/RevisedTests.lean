import Audit.RevisedReadings
import Audit.GuaranteeFindingTests

namespace Obligations.Audit.RevisedTests
open Consistency Composition RevisedBalances SettlementPaths SettlementSeries
open PaymentKnowledgeTests (doc date)
open SettlementSearchTests (penalty filed losses penny)
open RegistryEvidence (Notice)
open Surety (Moment)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def evidence : RegistryEvidence.File Moment := [⟨⟨9,0⟩,⟨5,0⟩⟩]

def revise (before after : BasisRecord) (_ : Unit) (xs : RegistryEvidence.File Moment) :=
  if xs.isEmpty then before else after

def opening (before after : BasisRecord) (high : Bool) (s : Date) :=
  endpoint high (records id evidence (revise before after) .bookGap () s)

def smaller : BasisRecord := .filed ⟨9,4,4,0⟩
def proved : BasisRecord := .loss ⟨⟨4,2,1⟩,5,some ⟨2,2,1⟩⟩
def fine : BasisRecord := .award (penalty 5 2) .bookGap

theorem changes :
    opening filed smaller true (date 6 8) = some 7 ∧
    opening filed smaller true (date 6 9) = some 4 ∧
    opening losses proved true (date 6 8) = some 4 ∧
    opening losses proved true (date 6 9) = some 2 ∧
    opening fine penny true (date 6 8) = some 4 ∧
    opening fine penny true (date 6 9) = none ∧
    opening fine penny true (date 4 9) = some 4 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def assess (reading : Penalty.MinimumUnitReading) (ch : Policy Unit) :=
  audit id evidence (revise fine penny) reading [] [doc 5 8 1 3] ch (date 6 9) [()]

theorem readings :
    assess .bookGap (fun _ => endpoint true) = .realized ∧
    assess .keepMinimum (fun _ => endpoint true) = .realized ∧
    assess .bookGap (fun _ _ => some 1) = .incompatible ∧
    endpoint true (SettlementReadings.under .keepMinimum penny) = some 1 ∧
    (ledger (opening fine penny true (date 6 9)) 3) .excess = none ∧
    (ledger (some 1) 3) .excess = some 2 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def stages : RegistryEvidence.File Moment := [⟨⟨10,0⟩,⟨5,0⟩⟩,⟨⟨8,0⟩,⟨4,0⟩⟩]
def disputed (_ : Unit) (xs : RegistryEvidence.File Moment) :=
  if xs.length = 1 then smaller else filed

theorem middle :
    endpoint true (records id stages disputed .bookGap () (date 7 7)) = some 7 ∧
    endpoint true (records id stages disputed .bookGap () (date 7 10)) = some 7 ∧
    audit id stages disputed .bookGap [] [] (fun _ _ => some 7) (date 7 10) [()] = .incompatible ∧
    audit id stages disputed .bookGap [] [] (fun _ => endpoint true) (date 7 10) [()] = .realized :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem noHistory :
    ¬ ∃ out, Witness (caseModel id stages disputed .bookGap [] [] (fun _ _ => some 7))
      (date 7 10) out :=
  ((audit_iff id stages disputed .bookGap [] [] (fun _ _ => some 7) (date 7 10) [()]
    (by intro i; cases i; decide)).2.1.mp middle.2.2.1).2

end Obligations.Audit.RevisedTests
