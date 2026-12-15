import Audit.BookAuthorArchivePrimary
import Audit.BookUnifiedComplete
namespace Obligations.Audit.BookExpenseLink
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookCashBankTests (L over award2 check2)
open BookBankGap (actual)
open BookBeneficiary (Point assigned)
open BookUnified (burden contribution ledger105)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def recourse : Recourse String String :=
  {demands := [⟨BookBank.ask ledger105,1⟩],
   permissions := [⟨"г","т","банк","наследник",BookBank.paidAt ledger105,⟨14,2⟩,420⟩],
   credits := some [("возмещение",⟨⟨15,1⟩,.principal,some "т",420⟩)]}

def evidence (s : Option Shares) (x : Nat) (c : Causation) : Dossier String String :=
  {guarantee := "г",demand := "т",respondent := "фонд",
   findings := [⟨⟨16,1⟩,[.unjustifiedDemand],some 400⟩],
   allocation := fun _ _ => s,
   expenses := [("кредит",⟨.principal,⟨15,1⟩,x,c⟩)]}

def evaluate (s : Option Shares) (x : Nat) (c : Causation) :=
  (assess (BookBank.file ledger105 true) recourse (evidence s x c) actual.cut).map
    fun a => (a.paymentLoss,a.bankCapitalCeiling,a.bankBalance,a.principalBalance)

theorem sample (x : Nat) :
    evaluate (some ⟨17,33,0⟩) x (.attributable .unjustifiedDemand) =
      .ok (⟨17,33,0⟩,some 30,17,33+x) := by rfl

theorem unresolved (x : Nat) (c : Causation) :
    evaluate none x c = .error .attribution := by rfl

end Obligations.Audit.BookExpenseLink
