import Audit.BookUnifiedTests
namespace Obligations.Audit.BookUnified
open BookBeneficiary BookCashBankTests BookBankGap
open PersonalLiquidationConsistency (Sequence)
open IndependentGuarantee.BeneficiaryLiability (Shares)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def validHistory (xs : List Point) :=
  (∀ r ∈ xs, r.reimbursed ≤ 420) ∧ compatible (anchors 450 50 xs)

def answer (xs : List Point) : Int :=
  50 - (lower (anchors 450 50 xs) 420 : Int)

variable (mode : BookCoercion.Reading) (part objected intact yes : Bool) (seq : Sequence)

theorem construct (xs : List Point) (v : validHistory xs) :
    joint mode part objected intact yes seq xs (answer xs) := by
  let f := lower (anchors 450 50 xs)
  have a : allowed f := lower_allowed _
  have h : extendsRows f (anchors 450 50 xs) := interpolates _ v.2
  have endRow : f 450 = 50 := h ⟨450,50⟩ (by simp [anchors])
  have l := a 450 420
  have u := a 420 450
  change joint _ _ _ _ _ _ xs (50 - (f 420 : Int))
  have hd : 0 ≤ 50 - (f 420 : Int) ∧ 50 - (f 420 : Int) ≤ 30 := by omega
  refine ⟨(BookCoercion.verified_exact ..).mpr hd,shares105 _ hd.1 hd.2,⟨?_,?_⟩,
    v.1,f,⟨a,h,admissible 450 50 xs f a h⟩,?_⟩
  · simp [BookRecourse.explains]
  · exact Nat.le_refl 420
  · change f 420 = (50 - (50 - (f 420 : Int))).toNat
    rw [show (50 : Int) - (50 - (f 420 : Int)) = f 420 by omega]
    simp

theorem complete (xs : List Point) :
    (∃ d, joint mode part objected intact yes seq xs d) ↔ validHistory xs := by
  constructor
  · rintro ⟨d,_,_,_,prev,f,h,eq⟩
    exact ⟨prev,((possible 450 50 xs 420 (burden d) (by decide)).mp ⟨f,h,eq⟩).1⟩
  · exact fun h => ⟨answer xs,construct mode part objected intact yes seq xs h⟩
end Obligations.Audit.BookUnified
