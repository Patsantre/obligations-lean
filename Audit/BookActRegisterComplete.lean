import Audit.BookActRegisterCompare
namespace Obligations.Audit.BookActRegister
open BookChoiceGroups UnilateralExercise
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def sample (v : Version) : Case := (BookCostRegister.sample BookCostRegister.base,v)
def trial (b : BusinessRelation) (g : Grant) (breach : Bool) : FileAct :=
  ⟨⟨"поставка","А","Б",b,fun _ => g⟩,⟨(),.received 6,true,breach⟩⟩
def special := trial .both {clause := true,agreedFee := 7,noticeDays := 2} true
def own (ext : Bool) := sample (.personal {clause := true} (.deemedDelivered 6) true ext)
def law (b : BusinessRelation) (permit : Bool) :=
  sample (.ordinary (trial b {clause := true,speciallyPermittedClause := permit} false) .sarbash)
variable (part objected intact yes : Bool) (seq : Sequence)
set_option quotPrecheck false
local notation "Sheet" => shared part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
local notation "P" => (12,15)
local notation "S" => sample (.ordinary special .sarbash)
local notation "J" => sample (.ordinary special .plenum54)
local notation "A" => sample (.annual 7 2 6 .sarbash)

theorem examples105 :
    Sheet S [J,A] true P (some 7) ∧ ¬ Sheet S [J] true P (some 8) ∧
    Sheet S [] true P none ∧ Sheet J [] true P none ∧
    Sheet A [sample (.annual 7 3 5 .plenum54)] true P none ∧
    ¬ Sheet A [sample (.annual 8 2 6 .sarbash)] true P none ∧
    ¬ Sheet (sample (.annual 0 0 5 .sarbash)) [] true P none ∧
    Sheet (own false) [own true] true P (some 5) ∧
    ¬ Sheet (own false) [own true] true P (some 6) ∧
    Sheet (law .actorOnly true) [law .addresseeOnly false] true P none ∧
    ¬ Sheet (law .actorOnly false) [law .addresseeOnly false] true P none := by
  simp only [← decision105]
  decide

theorem open105 :
    (¬ Sheet S [J] true P none) ∧ (¬ Sheet (own true) [own false] true P none) := by
  constructor
  · apply (readings105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] true P (some 7) (BookCostRegister.sample BookCostRegister.base) (BookCostRegister.sample BookCostRegister.base) special
      (by rw [← decision105]; decide)).mpr
    exact ⟨⟨8,rfl⟩,rfl,by decide,rfl⟩
  apply (private105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] true P (some 5) (BookCostRegister.sample BookCostRegister.base) (BookCostRegister.sample BookCostRegister.base)
    {clause := true} (.deemedDelivered 6) true (by rw [← decision105]; decide)).mpr
  decide

end Obligations.Audit.BookActRegister
