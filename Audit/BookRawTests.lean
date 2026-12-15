import Audit.BookRawExact
namespace Obligations.Audit.BookRaw
open BookVariable BookBeneficiary
open IndependentGuarantee.BeneficiaryLiability (Shares)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def run (r : Option Shares) := checked 9 5 6 4 r exampleRows
theorem unknown : run none = some (-3,-2) := by decide
theorem either : run (some ⟨1,4,0⟩) = some (-3,-3) ∧
    run (some ⟨2,3,0⟩) = some (-2,-2) := by decide
theorem wrong_total : run (some ⟨2,4,0⟩) = none := by decide
theorem extra_party : run (some ⟨1,3,1⟩) = none := by decide
theorem wrong_path : run (some ⟨3,2,0⟩) = none := by decide
theorem excess_loss : checked 9 10 6 4 none [] = none := by decide
end Obligations.Audit.BookRaw
