import Audit.BookExaminationTests
namespace Obligations.Audit.BookBeneficiary
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookCashBankTests (L fixedAmount)
open Surety (Moment)
variable {K P : Type}

def ledger := L fixedAmount
def bank := BookBank.file ledger true
def mandate (n : Nat) : Recourse String String :=
  {demands := [⟨BookBank.ask ledger,1⟩],
   credits := some [("возмещение",⟨⟨15,1⟩,.principal,some "т",n⟩)]}

def loss (expense : Nat) (cause : Causation := .attributable .unjustifiedDemand) :
    Dossier String String :=
  {guarantee := "г",demand := "т",respondent := "фонд",
   findings := [⟨⟨16,1⟩,[.unjustifiedDemand],some 0⟩],
   expenses := [("кредит",⟨.principal,⟨15,1⟩,expense,cause⟩)]}

def balances (n : Nat) (d : Dossier String String) :=
  (assess bank (mandate n) d ⟨18,3⟩).map fun a => (a.bankBalance,a.principalBalance)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem shifting (x : Nat) :
    balances 0 (loss x) = .ok (130,0+x) ∧
    balances 40 (loss x) = .ok (90,40+x) ∧
    balances 130 (loss x) = .ok (0,130+x) := by
  exact ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookBeneficiary
