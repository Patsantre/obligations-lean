import Audit.BookPayersExamples
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]

theorem reserved (held : Bool) :
    fixed lines (wires held) day "т" = held ∧
    test lines (wires held) day "т" 390 0 = !held ∧
    test lines (wires held) day "т" 420 0 = true := by
  cases held <;> decide

theorem competing :
    attainable lines (wires false) "т" 390 0 ∧
    attainable lines (wires false) "т" 420 0 ∧
    uniquePair (attainable lines (wires true) "т") := by
  rw [←test_iff _ _ _ (time false) _ (member false),←test_iff _ _ _ (time false) _ (member false),
    ←fixed_iff _ _ _ (time true) _ (member true)]
  decide

def otherFirst := BookImpute.binary 1 2 true false
def targetFirst := BookImpute.binary 2 1 false true

theorem byRank :
    ranked lines (wires false) day "т" "д" otherFirst 390 ∧
    ranked lines (wires false) day "т" "д" targetFirst 420 ∧
    ¬ ranked lines (wires false) day "т" "д" otherFirst 420 := by
  have ok : namedOK lines (wires false) :=
    ((exact _ _ _ (time false) _ (member false) _ _).mp competing.1).1
  have first : scheduled lines (wires false) day "т" "д" otherFirst 390 :=
    ⟨.firstThen .second,rfl,by unfold PaymentAllocation.Order.Allows;decide⟩
  have second : scheduled lines (wires false) day "т" "д" targetFirst 420 :=
    ⟨.firstThen .first,rfl,by unfold PaymentAllocation.Order.Allows;decide⟩
  have law := order_iff lines _ day (time false) "т" "д" rfl rfl
  refine ⟨(law _ _).mpr ⟨ok,first⟩,(law _ _).mpr ⟨ok,second⟩,fun h => ?_⟩
  have impossible := determined _ _ _ _ _ _ _ _ first ((law _ _).mp h).2
  contradiction

end Obligations.Audit.BookPayers
