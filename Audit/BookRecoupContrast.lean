import Audit.BookRecoupCases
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

def twoStages (known : Bool) (d b p e : Nat) :=
  let doc := {claim known p with
    allocation := fun s _ => if s.principal = 420 then some ⟨d,50-d,0⟩
      else if known && s.principal == 410 then some ⟨25,25,0⟩ else none
    restored := [("первое",⟨.principal,.capital,⟨16,2⟩,p⟩),
      ("банк",⟨.guarantor,.capital,⟨16,2⟩,b⟩),
      ("расход",⟨.principal,.expense "кредит",⟨18,2⟩,e⟩)]}
  (assess (BookBank.file ledger105 true) instalments doc actual.cut).map
    fun a => (a.bankBalance,a.principalBalance,a.bankCapitalCeiling)

def entries (b p e : Nat) : List Credit := [⟨410,b,p,0⟩,⟨420,b,p,e⟩]

theorem isolated (date : Bool) :
    twoStages true 10 5 20 4 = .ok (5,23,some 25) ∧
    remaining ledger105.principal 40 7 20 4 = .ok 23 ∧
    remaining ledger105.contract.bank 10 0 5 0 = .ok 5 ∧
    ¬ ∃ u v, combined .author date 10 0 (asks []) knownSplit 7
      (.attributable .unjustifiedDemand) (entries 5 20 4) u v := by
  refine ⟨rfl,by rw [formula],by rw [formula],?_⟩
  rintro ⟨u,v,_,_,_,_,_,⟨_,_,f,law,eq,_⟩,_⟩
  have prev : f 410 = 25 := law.2.1 ⟨410,25⟩ (.tail _ (.tail _ (.head _)))
  have lastShare : f 420 = 40 := eq
  have := law.1 420 410
  omega

theorem withHistory (date : Bool) :
    twoStages true 15 5 20 4 = .ok (10,18,some 25) ∧
    primary date knownSplit (entries 5 20 4) 10 18 := by
  refine ⟨rfl,?_⟩
  unfold primary
  rw [← check_exact]
  cases date <;> decide

end Obligations.Audit.BookRecoup
