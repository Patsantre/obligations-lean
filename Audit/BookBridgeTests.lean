import Audit.BookBridgeSolution
namespace Obligations.Audit.BookBridge
open IndependentGuarantee.Cover BookRecourse BookBeneficiary

def sample : Case := ⟨10,4,0,6,[⟨3,1⟩],5⟩
def prior : Line := ⟨10,4,0,6⟩
set_option maxRecDepth 8192
theorem apart :
    amounts .full [] sample = [9,8,7] ∧
    BookRecourse.check .full [prior] 2 = true := by decide
theorem conflict : ¬ ∃ n, possibleAt .full [prior] sample n :=
  (no_solution ..).mp (by decide)
theorem restored : amounts .full [prior] {sample with approved := 7} = [7] := by decide
theorem partialPayment : amounts .full [prior] {sample with burden := 2} = [6,5,4] := by decide

end Obligations.Audit.BookBridge
