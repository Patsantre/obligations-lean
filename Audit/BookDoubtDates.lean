import Audit.BookDoubtLinked
namespace Obligations.Audit.BookDoubt
open IndependentGuarantee IndependentGuarantee.GuaranteeResponse
open Surety (Moment)
open BookAnnex (file doc Ground Cause reason cost)
open BookUnified (ledger105 burden)
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

open BeneficiaryLiability
open BookAuthorArchive BookCoercion BookFill.ChargeTests
open BookBeneficiary (Point)
open BookExpenseLink (recourse split)
open BookAnnex (dossier)
variable (mode : Reading) (date : Bool) (d : Int) (court : Nat)
    (q : Journal → Nat → Prop) (xs : List Point) (g : Ground)
    (x y : Nat) (a b : Cause) (u v : Nat)
local notation "D" => dossier (BookAnnex.grounds g) (some (split d)) x y (reason a) (reason b)
local notation "End" => BookBankGap.actual.cut
local notation "All" => BookAnnex.together mode date d court q xs g x y a b u v

def phase :=
  if date then account mode false false false false .liquidationFirst d
    200 9 300 700 majorSale accountMajor court q g x y a b u v
  else account mode true true true true .deathFirst d
    100 8 500 300 partialSale accountMinor court q g x y a b u v

theorem phase_iff :
    phase mode date d court q g x y a b u v ↔
    BookAnnex.atDate mode date d court q g x y a b u v := by
  rw [BookAnnex.atDate_iff,dated_iff]
  cases date
  · simp only [phase,Bool.false_eq_true,if_false,account_iff]
    rw [revised105 mode true true true true .deathFirst d 100 8 500 300 partialSale accountMinor
      minor resaleMinor registeredMinor rfl court q]
    rfl
  simp only [phase,if_true,account_iff]
  rw [revised105 mode false false false false .liquidationFirst d 200 9 300 700 majorSale accountMajor
    laterSale resaleMajor registeredMajor rfl court q]
  rfl

end Obligations.Audit.BookDoubt
