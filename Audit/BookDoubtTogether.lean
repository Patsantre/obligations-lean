import Audit.BookDoubtAward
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

def timeline :=
  outstanding true = .ok (false,[]) ∧
  delivered true true = .ok [(some start,.timely),(some start,.timely)] ∧
  process start = .ok (some (14,18,[],.suspended debt resume)) ∧
  process resume = .ok (some (14,18,[],.payAfterHold debt)) ∧
  process ⟨14,2⟩ = .ok (some (14,18,[],.ordinary .noBalance))

def joined (fs : List Finding) := timeline ∧ All ∧ matchAt d g x y a b u v fs

theorem archive105 (fs : List Finding) (eq : BookFinding.equivalent (D).findings fs) :
    joined mode date d court q xs g x y a b u v fs ↔ All := by
  refine ⟨fun h => h.2.1, fun h => ⟨⟨copy.1,messages.1,sequence⟩,h,?_⟩⟩
  exact (match_iff d g x y a b u v fs eq).mpr
    (holds mode date d court q xs g x y a b u v h)

theorem check105 (fs : List Finding) (eq : BookFinding.equivalent (D).findings fs) (qs : Queries) :
    BookAnnex.check mode date d court xs g x y a b u v qs = true ↔
      joined mode date d court (asks qs) xs g x y a b u v fs :=
  (BookAnnex.check_exact ..).trans
    (archive105 mode date d court (asks qs) xs g x y a b u v fs eq).symm

end Obligations.Audit.BookDoubt
