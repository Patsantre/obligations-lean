import Audit.BookDoubtHindsight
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

def matchAt (fs : List Finding) :=
  ∃ z, assess file recourse {D with findings := fs} End = .ok z ∧
    (z.paymentLoss,z.bankCapitalCeiling,z.bankBalance,z.principalBalance) =
      (split d,some 30,u,v)

theorem match_iff (fs : List Finding) (eq : BookFinding.equivalent (D).findings fs) :
    matchAt d g x y a b u v fs ↔ BookAnnex.balances g d x y a b u v := by
  unfold matchAt BookAnnex.balances BookAnnex.compute
  simp only [←BookFinding.award_iff file recourse D End eq]
  change (∃ z, assess file recourse D End = .ok z ∧ _) ↔ _
  cases assess file recourse D End <;> simp [Except.map]

theorem holds (proof : All) : BookAnnex.balances g d x y a b u v :=
  ((BookAnnex.atDate_iff ..).mp proof.1).2

end Obligations.Audit.BookDoubt
