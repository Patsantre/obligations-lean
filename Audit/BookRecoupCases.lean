import Audit.BookRecoupJoint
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

def schedule (r : Nat) : List Credit := [⟨410,0,r,0⟩,⟨420,12,r,4⟩]
def knownSplit : List Point := [⟨410,25⟩]
def primary (date : Bool) (xs : List Point) (cs : List Credit) (b p : Nat) :=
  combined .author date 15 0 (asks []) xs 7 (.attributable .unjustifiedDemand) cs b p

theorem examples (date : Bool) :
    primary date knownSplit (schedule 25) 3 13 ∧
    ¬ primary date knownSplit (schedule 26) 3 12 ∧
    primary date [] (schedule 26) 3 12 := by
  unfold primary
  rw [← check_exact,← check_exact,← check_exact]
  cases date <;> decide

def earlyBank : List Credit := [⟨410,16,0,0⟩]

def special (r : Nat) :=
  let doc := {claim true 0 with
    restored := [("банк",⟨.guarantor,.capital,⟨16,2⟩,r⟩)]}
  (assess (BookBank.file ledger105 true) instalments doc actual.cut).map
    fun a => (a.bankBalance,a.principalBalance)

theorem final_date_matters (date : Bool) :
    checkBands 50 (bands knownSplit 15 earlyBank) = true ∧
    special 15 = .ok (0,42) ∧ special 16 = .error .doubleRecovery ∧
    ¬ ∃ u v, primary date knownSplit earlyBank u v := by
  refine ⟨by decide,rfl,rfl,?_⟩
  rintro ⟨u,v,_,_,_,_,_,viableClaim,_⟩
  have h : 16 ≤ 15 := viableClaim.2.1
  contradiction

theorem separate_heads :
    remaining ledger105.principal 35 7 26 4 = .ok 12 ∧
    remaining ledger105.principal 35 7 25 5 = .ok 12 ∧
    remaining ledger105.principal 35 7 22 8 = .ok 13 ∧
    ¬ viable knownSplit 15 [⟨420,0,22,8⟩] 7 := by
  refine ⟨by rw [formula],by rw [formula],by rw [formula],?_⟩
  intro h
  have bad : 8 ≤ 7 := (final_limits _ _ _ _ h).2.2
  contradiction

end Obligations.Audit.BookRecoup
