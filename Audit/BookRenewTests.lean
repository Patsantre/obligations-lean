import Audit.BookUnionTests
import Obligations.Novation
namespace Obligations.Audit.BookRenew
open Novation BookOverdue

def consent (x y : Nat) (keep own : Bool) :=
  let old : Discharge.Target String Nat := ⟨"old","a",10,20⟩
  let newDebt : Discharge.Target String Nat := ⟨"new","b",10,20⟩
  let yes := BookStaff.evidence (some true)
  let a : Deed Nat := {
    id := "n",signed := day 10,debtor := 10,creditor := 20,originals := [⟨old,⟨.money "R",.sale⟩,.whole⟩],
    replacement := ⟨newDebt,⟨.money "R",.loan⟩,1,true,day 25⟩,intent := .replace,
    debtorAssented := yes,creditorAssented := yes,form := yes,essentialTerms := yes,permittedByLawAndNature := yes,
    consents := [⟨"p",old,newDebt,30,day x,.decided true (day y)⟩]}
  a.continues ⟨"p",.pledge,old,if own then 10 else 30,keep,.whole⟩ (day 20)

theorem timing : consent 10 20 true false = .ok true ∧ consent 11 20 true false = .ok false ∧
    consent 10 21 true false = .error (.factNeeded "p") := by exact ⟨rfl,rfl,rfl⟩

theorem irrelevant (x y : Nat) : consent x y true true = .ok true ∧
    consent x y false false = .ok false := by exact ⟨rfl,rfl⟩
end Obligations.Audit.BookRenew
