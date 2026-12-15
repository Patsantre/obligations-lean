import Audit.BookVariableConcrete
namespace Obligations.Audit.BookVariable
open BookBeneficiary
open IndependentGuarantee.BeneficiaryLiability (Shares)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def exampleRows : List Point := [⟨3,1⟩,⟨5,3⟩]

theorem signed : amounts ⟨9,5,6,4,none⟩ exampleRows = some (-3,-2) := by decide
theorem pinned : amounts ⟨9,5,6,4,some 4⟩ exampleRows = some (-3,-3) := by decide
theorem incompatible : amounts ⟨9,5,6,4,some 2⟩ exampleRows = none := by decide
theorem earlier : amounts ⟨9,5,4,4,none⟩ exampleRows = none := by decide
theorem no_loss : amounts ⟨0,0,0,1,none⟩ [] = some (-1,-1) := by decide
theorem old : amounts ⟨450,50,420,0,none⟩ [BookUnified.firstRecord] = some (15,25) := by decide
end Obligations.Audit.BookVariable
