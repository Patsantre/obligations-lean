import Audit.BookTransferLogTogether
namespace Obligations.Audit.BookTransferLog
open BookBeneficiary
open BookExpenseLink (recourse evidence)
open BookUnified (burden contribution ledger105)
open BookBankGap (actual)
open BookAuthorArchive (Journal Queries asks)
open BookCoercion (Reading)
open IndependentGuarantee.BeneficiaryLiability (Causation)
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
open Surety (Moment)
open BookRecoup (Credit)
open IndependentGuarantee.Variation (Reimbursement)
open IndependentGuarantee.BeneficiaryLiability (Restoration)

open IndependentGuarantee.Variation hiding Moment

def first : Back := ("часть 1",⟨⟨15,1⟩,.principal,some "т",410⟩)
def second : Back := ("часть 2",⟨⟨17,1⟩,.principal,some "т",10⟩)
def compensation (t : Moment) (n : Nat) : Refund := ("основное",⟨.principal,.capital,t,n⟩)
def refund (n : Nat) : Refund := ("банк",⟨.guarantor,.capital,⟨18,1⟩,n⟩)
def expense : Refund := ("проценты",⟨.principal,.expense "кредит",⟨18,2⟩,4⟩)
def known : Report := [(⟨16,2⟩,25)]

def sample (t : Moment) := merge [first,second] [compensation t 26,refund 12,expense]
def base (date : Bool) (xs : List Row) :=
  joint .author date 15 0 (asks []) xs known 7 (.attributable .unjustifiedDemand) 3 12

theorem timing (date : Bool) :
    ¬ base date (sample ⟨17,0⟩) ∧ base date (sample ⟨17,1⟩) ∧ base date (sample ⟨17,2⟩) := by
  unfold base
  rw [← check_exact,← check_exact,← check_exact]
  cases date <;> decide

theorem recorded (date : Bool) :
    verified .author date 15 0 (asks []) (BookRecoup.instalments.credits.getD [])
      (BookRecoup.claim true 25).restored known 7 (.attributable .unjustifiedDemand) 3 13 ∧
    ¬ verified .author date 15 0 (asks []) (BookRecoup.instalments.credits.getD [])
      (BookRecoup.claim true 26).restored known 7 (.attributable .unjustifiedDemand) 3 12 := by
  rw [← exact105,← exact105]
  cases date <;> decide

def zeroBack : Back := (first.1,{first.2 with amount := 0})

theorem zero_id :
    (account [first,zeroBack,second]).returnsThrough actual.cut = .error .repaymentRecord ∧
    inspect (merge [first,zeroBack,second] []) = false ∧
    inspect (merge [first,second] [compensation ⟨17,1⟩ 0,compensation ⟨17,1⟩ 26]) = true :=
  ⟨rfl,rfl,rfl⟩

theorem reused (date : Bool) :
    ¬ base date (right (first.1,(refund 12).2) :: sample ⟨17,1⟩) := by
  intro h
  have ok := (inspect_iff _).mpr h.1
  have bad : inspect (right (first.1,(refund 12).2) :: sample ⟨17,1⟩) = false := by decide
  exact Bool.noConfusion (bad.symm.trans ok)

end Obligations.Audit.BookTransferLog
