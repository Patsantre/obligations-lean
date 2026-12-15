import Audit.BookExpenseLinkFamily
namespace Obligations.Audit.BookExpenseLink
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookCashBankTests (L over award2 check2)
open BookBankGap (actual)
open BookBeneficiary (Point assigned)
open BookUnified (burden contribution ledger105)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
open BookAuthorArchive BookCoercion BookFill.ChargeTests

def twoAccounts (i : Bool) : List Point :=
  if i then [⟨415,31⟩] else [⟨410,25⟩]

def noRequests : Journal → Nat → Prop := fun _ _ => False

theorem separate (date i : Bool) (x : Nat) :
    together .author date 15 0 noRequests (twoAccounts i)
      x (.attributable .unjustifiedDemand) 15 (35+x) := by
  apply (exact105 ..).mpr
  exact ⟨by cases i <;> decide,rfl,⟨fun _ _ h => False.elim h,fun _ _ _ _ h => False.elim h⟩,
    rfl,x,rfl,rfl⟩

theorem incompatible (date : Bool) (x : Nat) :
    ¬ ∃ d b p, family twoAccounts .author date 0 noRequests x
        (.attributable .unjustifiedDemand) d b p := by
  rintro ⟨d,b,p,_,⟨f,_,base,ok⟩,_⟩
  have a : f 410 = 25 := (ok false).2.1 ⟨410,25⟩ (.tail _ (.tail _ (.head _)))
  have z : f 415 = 31 := (ok true).2.1 ⟨415,31⟩ (.tail _ (.tail _ (.head _)))
  have diff := base.1 415 410
  omega

theorem unavailable (mode : Reading) (date : Bool) (x : Nat) (d : Int)
    (q : Journal → Nat → Prop) (xs : List Point) (b p : Nat) :
    ¬ together mode date d (fee mode) q xs (x+1) .unresolved b p := by
  intro h
  obtain ⟨e,a,_⟩ := ((exact105 ..).mp h).2.2.2.2
  simp [extra] at a

end Obligations.Audit.BookExpenseLink
