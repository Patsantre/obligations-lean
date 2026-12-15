import Audit.BookEarlyRegisterCross
namespace Obligations.Audit.BookEarlyRegister
open BookChoiceGroups PerformanceTerm
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option quotPrecheck false


def sample (actor other accepted safe : Bool) : Case :=
  (BookTermRegister.one,⟨{},⟨actor,other⟩,accepted,safe⟩)
def one := sample true false false true
def granted := sample false false false true
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => fun i j => shared part objected intact yes seq 15 (exampleFile 6)
  none Bill single [] [] i j true (12,15) none



theorem examples105 :
    (Sheet) one [sample false true false true] ∧
    ¬ (Sheet) one [granted] ∧ ¬ (Sheet) one [sample true false false false] ∧
    ¬ (Sheet) one [sample true false true true] ∧
    (Sheet) granted [sample false false false false] ∧
    (Sheet) (sample true true true false) [sample true true true true] ∧
    (result one 3).1 = none ∧
    (result one 4).1 = some (⟨.permittedEarly,false,false⟩,⟨.earlyWithoutRight,false,true⟩) ∧
    (result one 4).2.1 = some (⟨.withinPeriod,false,false⟩,⟨.withinPeriod,false,false⟩) ∧
    (result one 5).2.2 = some (⟨.permittedEarly,false,false⟩,⟨.earlyWithoutRight,false,true⟩) := by
  simp only [← decision105]
  decide

theorem boundary105 :
    (Sheet) one [sample false true false true] ∧
    (∀ d, 2 < d → denied true (result one d).2.1 = some false) ∧
    flagged true (result one 4).1 = some true ∧
    (offset ⟨5,11,by decide⟩ one.2 true 4).eventAsOf 4 = none ∧
    (offset ⟨3,9,by decide⟩ one.2 true 4).eventAsOf 4 = some ⟨4,1500⟩ ∧
    conflict (result one 5).2.2 := by
  have ok := (examples105 part objected intact yes seq).1
  refine ⟨ok,?_,rfl,rfl,rfl,?_⟩
  · intro d lt
    exact (contrast105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
      one _ true (12,15) none ok one (by simp) rfl (by decide) true d lt).1
  apply (regime105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
      one _ true (12,15) none ok one (by simp) 5).mpr
  exact ⟨⟨⟨6,12,by decide⟩,rfl,by decide⟩,by decide,rfl⟩

end Obligations.Audit.BookEarlyRegister
