import Audit.BookExpenseLinkConflict
import Audit.BookRestoredInterval
namespace Obligations.Audit.BookRecoup
open BookBeneficiary
open BookExpenseLink (recourse evidence)
open BookUnified (burden contribution ledger105)
open BookBankGap (actual)
open BookAuthorArchive (Journal Queries asks)
open BookCoercion (Reading)
open IndependentGuarantee.BeneficiaryLiability (Causation)
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

open IndependentGuarantee.BeneficiaryLiability
open IndependentGuarantee.Variation (Recourse)

def instalments : Recourse String String :=
  {recourse with credits := some [
    ("часть 1",⟨⟨15,1⟩,.principal,some "т",410⟩),
    ("часть 2",⟨⟨17,1⟩,.principal,some "т",10⟩)]}

def claim (known : Bool) (credit : Nat) :=
  {evidence none 7 (.attributable .unjustifiedDemand) with
    allocation := fun s _ => if s.principal = 420 then some ⟨15,35,0⟩
      else if known && s.principal == 410 then some ⟨25,25,0⟩ else none
    restored := [("первое",⟨.principal,.capital,⟨16,2⟩,credit⟩),
      ("банк",⟨.guarantor,.capital,⟨18,1⟩,12⟩),
      ("расход",⟨.principal,.expense "кредит",⟨18,2⟩,4⟩)]}

def balance (known : Bool) (credit : Nat) :=
  (assess (BookBank.file ledger105 true) instalments (claim known credit) actual.cut).map
    fun a => (a.bankBalance,a.principalBalance,a.bankCapitalCeiling)

theorem observed :
    balance true 25 = .ok (3,13,some 18) ∧
    balance true 26 = .error .doubleRecovery ∧
    balance false 26 = .ok (3,12,some 18) := by
  exact ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookRecoup
