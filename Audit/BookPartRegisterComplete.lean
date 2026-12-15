import Audit.BookPartRegisterRefusal
namespace Obligations.Audit.BookPartRegister
open BookChoiceGroups BookTerms PartialPerformance
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def sample (v : Version) : Case := (BookActRegister.own false,v)
def trial (src : PartialPerformance.Source) (n k : Nat) :=
  sample ⟨.divisible,[⟨n,k,src⟩]⟩

def plain := sample ⟨.divisible,[]⟩
def byLaw := trial .statute 300 100
def byCustom := trial .custom 300 100
def refusal : Step := ⟨100,false,true⟩
def first : Step := ⟨200,true,false⟩
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => fun i j => shared part objected intact yes seq 15 (exampleFile 6)
  none Bill single [] [] i j true (12,15) none
local notation "Test" => fun i j => objections part objected intact yes seq 15 (exampleFile 6)
  none Bill single [] [] i j true (12,15) none

theorem examples105 :
    (Sheet) plain [] ∧ (Sheet) byLaw [byCustom] ∧ ¬ (Sheet) byLaw [plain] ∧
    (Sheet) plain [trial .terms 501 100,trial .terms 300 300] ∧
    ¬ (Sheet) (sample ⟨.impossible,[]⟩) [] ∧ ¬ (Sheet) (sample ⟨.together,[]⟩) [] ∧
    (Test) byLaw [byCustom] [first] refusal ∧ ¬ (Test) byLaw [byCustom] [] refusal ∧
    ¬ (Test) plain [] [first] refusal := by
  simp only [refusal105,← decision105]
  decide

theorem sharp105 :
    (Sheet) plain [] ∧ (Sheet) byLaw [] ∧ ¬ (Sheet) plain [byLaw] ∧
    ∀ s, result (basis plain) plain.2 [s] = result (basis byLaw) byLaw.2 [s] := by
  refine ⟨by simp only [← decision105]; decide,by simp only [← decision105]; decide,
    by simp only [← decision105]; decide,?_⟩
  intro s
  change trace true [] 500 [s] = trace true [⟨300,100,.statute⟩] 500 [s]
  simp [trace,evaluate,allows]

theorem voluntaryExample :
    advisable .divisible (rule true []) ⟨300,100⟩ true ∧
    ¬ (assessed .divisible (rule true [])).MustAccept ⟨300,100⟩ :=
  (optional ..).mp rfl

end Obligations.Audit.BookPartRegister
