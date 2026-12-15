import Audit.BookDebtFormPublic
namespace Obligations.Audit.BookDebtForm
open DebtAssumption BookIncoming
open Surety (Moment)
open ClaimTransfer.Formality (FileFacts Reference Medium Level Instrument)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open ClaimTransfer.Formality (Effect Knowledge)
def ref : Reference Nat Nat := ⟨1,3,6,7,some [2]⟩
def sample (orig agreed : Level) (medium : Medium) (good proof void : Bool) (reg : Nat) :
    FileFacts Nat Nat :=
  {source := 1,agreed := signed,completeThrough := cut,originalForm := some orig,
   agreedForConclusion := agreed,originalRegistry := some 11,formSettledOn := some cut,
   instruments := [⟨if good then ref else {ref with rights := some [12]},signed,cut,medium⟩],
   otherProof := if proof then .termsEstablishedIndependently else .witnessesAlone,
   provedOn := some cut,writingRule := if void then .expressInvalidity else .proofRestriction,
   entries := [⟨ref,11,if reg = 0 then .application else .registered,⟨reg+8,0⟩⟩]}

def run (f : FileFacts Nat Nat) (k : Knowledge) : List Nat :=
  let verdict := match a.decide (caseFile f) cut cut with
    | .ok d => match d.finding with
      | .transferred => 0
      | .form .invalid => 1
      | .form .notConcluded => 2
      | _ => 99
    | .error (.form .formEvidence) => 3
    | _ => 99
  let effect := match a.registration (caseFile f) 8 cut cut k with
    | .ok .registered => 0
    | .ok .protectedThirdParty => 1
    | .ok .informedThirdParty => 2
    | .ok .knowledgeEvidence => 3
    | .ok .noTransfer => 4
    | .error (.form .formEvidence) => 5
    | _ => 99
  [verdict,effect]

theorem distinctions :
    run (sample .written .oral .oral true true false 0) .neitherKnewNorShouldKnow = [0,1] ∧
    run (sample .written .oral .oral true false false 1) .knewOrShouldKnow = [3,5] ∧
    run (sample .written .written .oral true true false 1) .knewOrShouldKnow = [2,4] ∧
    run (sample .notarial .oral (.paper true) true true false 1) .knewOrShouldKnow = [1,4] ∧
    run (sample .notarial .oral (.notarized true true) true true false 1) .unresolved = [0,0] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookDebtForm
