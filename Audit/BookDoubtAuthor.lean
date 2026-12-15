import Audit.BookDoubtTogether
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

theorem author105 (valid : BookUnified.validHistory xs) (i j : Nat)
    (left : cost g x a = some i) (right : cost g y b = some j)
    (requests : demands (record date) endDate (atDay date) (cap date) q)
    (fs : List Finding)
    (eq : BookFinding.equivalent
      [⟨⟨16,1⟩,BookAnnex.grounds g,some 400⟩] fs) :
    joined .author date (BookUnified.answer xs) 0 q xs g x y a b
      ((BookUnified.answer xs).toNat+i) (burden (BookUnified.answer xs)+j) fs := by
  apply (archive105 .author date _ 0 q xs g x y a b _ _ fs eq).mpr
  exact BookAnnex.author105 xs valid g x y a b i j left right date q requests

theorem sample (date : Bool) :
    joined .author date 15 0 (asks []) [] .both 3 7 .document .demand 18 42
      [BookFinding.a,BookFinding.b,BookFinding.c] := by
  apply (archive105 .author date 15 0 (asks []) [] .both 3 7 .document .demand 18 42 _ ?_).mpr
  · exact (BookAnnex.mixed date).1
  change BookFinding.equivalent [BookFinding.a] _
  have eq : ∀ f ∈ [BookFinding.a,BookFinding.b,BookFinding.c],
        f.knownAt = BookFinding.a.knownAt ∧ BookFinding.same BookFinding.a f := by
      intro f m
      simp at m
      rcases m with rfl|rfl|rfl <;> exact ⟨rfl,(BookFinding.same_iff ..).mp (by decide)⟩
  constructor
  · intro f h
    simp at h
    subst f
    exact ⟨_,.head _,rfl,BookFinding.reflexive _⟩
  intro f m
  exact ⟨_,.head _,(eq f m).1.symm,BookFinding.symmetric (eq f m).2⟩

end Obligations.Audit.BookDoubt
