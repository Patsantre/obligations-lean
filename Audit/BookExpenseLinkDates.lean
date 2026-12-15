import Audit.BookExpenseLinkStatement
namespace Obligations.Audit.BookExpenseLink
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookCashBankTests (L over award2 check2)
open BookBankGap (actual)
open BookBeneficiary (Point assigned)
open BookUnified (burden contribution ledger105)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
open BookAuthorArchive BookCoercion BookFill.ChargeTests

def atDate (mode : Reading) (date : Bool) (d : Int) (fee : Nat)
    (q : Journal → Nat → Prop) (x : Nat) (c : Causation) (b p : Nat) :=
  if date then linked mode false false false false .liquidationFirst d
    200 9 300 700 majorSale accountMajor fee q x c b p
  else linked mode true true true true .deathFirst d
    100 8 500 300 partialSale accountMinor fee q x c b p

theorem atDate_iff (mode : Reading) (date : Bool) (d : Int) (fee : Nat)
    (q : Journal → Nat → Prop) (x : Nat) (c : Causation) (b p : Nat) :
    atDate mode date d fee q x c b p ↔ dated mode date d fee q ∧ settled d x c b p := by
  cases date
  · exact link_iff mode true true true true .deathFirst d
      100 8 500 300 partialSale accountMinor fee q x c b p
  exact link_iff mode false false false false .liquidationFirst d
    200 9 300 700 majorSale accountMajor fee q x c b p

end Obligations.Audit.BookExpenseLink
