import Audit.BookTermRegisterDecision
namespace Obligations.Audit.BookTermRegister
open BookChoiceGroups PerformanceTerm
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option quotPrecheck false


def sample (closed : List Nat) (period : Allowance) : Case :=
  (BookThirdRegister.one,⟨1500,by decide,⟨closed⟩,generalDemand,2,.received 5,period,3,false⟩)
def one := sample [] generalDemand
def pause := (List.range 23).map (· + 12)
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => fun i j => shared part objected intact yes seq 15 (exampleFile 6)
  none Bill single [] [] i j true (12,15) none


theorem examples105 :
    (Sheet) one [] ∧ (Sheet) one [sample [10] generalDemand] ∧
    ¬ (Sheet) one [sample [11] generalDemand] ∧ ¬ (Sheet) one [sample [] loanDemand] ∧
    ¬ (Sheet) (sample [1] generalDemand) [] ∧ ¬ (Sheet) (sample [4] generalDemand) [] ∧
    (Sheet) (sample pause generalDemand) [sample pause loanDemand] ∧
    result one 3 = ((.awaitingEvent,true),(.determined ⟨3,9,by decide⟩,false),(.awaitingDemand,false)) ∧
    result one 4 = ((.determined ⟨5,11,by decide⟩,false),(.determined ⟨3,9,by decide⟩,false),(.awaitingDemand,true)) ∧
    ask one.2 5 = (.determined ⟨6,12,by decide⟩,false) := by
  simp only [← decision105]
  decide

theorem persistence105 :
    (Sheet) one [] ∧ (BookReceiveRegister.entry one.1.1.2 4).common = some 1500 ∧
    ∀ d, advance one.1 one.2 false d ≠ advance one.1 one.2 true d ↔ 2 ≤ d := by
  have ok := (examples105 part objected intact yes seq).1
  refine ⟨ok,rfl,?_⟩
  intro d
  have s : split one.1 one.2 := ⟨rfl,by decide,by decide⟩
  exact (crossing105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
    one [] true (12,15) none ok one (by simp) d).trans (and_iff_left s)


end Obligations.Audit.BookTermRegister

