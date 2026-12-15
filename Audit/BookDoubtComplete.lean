import Audit.BookDoubtDates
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

def verified (fs : List Finding) :=
  timeline ∧ (phase mode date d court q g x y a b u v ∧ BookExpenseLink.history xs d) ∧
    matchAt d g x y a b u v fs

variable (fs : List Finding)
local notation "Eqv" => BookFinding.equivalent [BookFinding.report (BookAnnex.grounds g)] fs
local notation "Verified" => verified mode date d court q xs g x y a b u v fs

theorem replacePlan : Verified ↔ joined mode date d court q xs g x y a b u v fs := by
  rw [verified,phase_iff]
  rfl

theorem test105 (eq : Eqv) (qs : Queries) :
    BookAnnex.check mode date d court xs g x y a b u v qs = true ↔
      verified mode date d court (asks qs) xs g x y a b u v fs :=
  (check105 mode date d court xs g x y a b u v fs eq qs).trans
    (replacePlan mode date d court (asks qs) xs g x y a b u v fs).symm

theorem complete105 (eq : Eqv) :
    (∃ delta l r, verified mode date delta court q xs g x y a b l r fs) ↔
    BookUnified.validHistory xs ∧ court = fee mode ∧
    demands (record date) endDate (atDay date) (cap date) q ∧
    (∃ i, cost g x a = some i) ∧ (∃ j, cost g y b = some j) := by
  rw [←BookAnnex.exists_iff]
  apply exists_congr
  intro delta
  apply exists_congr
  intro l
  apply exists_congr
  intro r
  exact (replacePlan ..).trans (archive105 mode date delta court q xs g x y a b l r fs eq)

theorem primary105 (eq : Eqv) (valid : BookUnified.validHistory xs) (i j : Nat)
    (left : cost g x a = some i) (right : cost g y b = some j)
    (requests : demands (record date) endDate (atDay date) (cap date) q) :
    verified .author date (BookUnified.answer xs) 0 q xs g x y a b
      ((BookUnified.answer xs).toNat+i) (burden (BookUnified.answer xs)+j) fs :=
  (replacePlan ..).mpr (author105 date q xs g x y a b valid i j left right requests fs eq)

theorem instance105 (date : Bool) :
    verified .author date 15 0 (asks []) [] .both 3 7 .document .demand 18 42
      [BookFinding.a,BookFinding.b,BookFinding.c] :=
  (replacePlan ..).mpr (sample date)

end Obligations.Audit.BookDoubt
