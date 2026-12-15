import Audit.BookAssentRule
namespace Obligations.Audit.BookAssent
open ClaimTransfer
variable {K P : Type}
open Admission

def voters (waive : Bool) (atDay : Nat) : Admission.Case Nat Nat Nat :=
  let f := deal true false .book2016
  {ledger := f,group := .solidary [3,7,8] (if waive then some ⟨1,true,⟨1,0⟩,.only [7]⟩ else none)
   assents := [⟨5,f.proposal.move,7,⟨atDay,0⟩,false⟩], knewMissingFor := [7,8]}

def vote (waive : Bool) (day : Nat) :=
  ((voters waive day).review ⟨8,0⟩).map
    fun r => (r.missingAtTransfer,r.missingAtReview,r.approvalEffect)

theorem one : vote true 5 = .ok ([],[],.ordinary) ∧
    vote true 6 = .ok ([7],[],.ordinary) ∧ vote true 9 = .ok ([7],[7],.challengeable) := by
  repeat' first | rfl | apply And.intro

theorem two : vote false 6 = .ok ([7,8],[8],.challengeable) := by rfl

def prohibited (cash : Bool) : Admission.Case Nat Nat Nat :=
  {ledger := deal cash true .book2016, covenant := .prohibition}

theorem ban : read (prohibited true) = .ok (0,true,.passed,6) ∧
    read (prohibited false) = .ok (0,true,.challengeable .former382,6) := by
  constructor <;> rfl

end Obligations.Audit.BookAssent
