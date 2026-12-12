import Audit.ChoiceEarmarkedPortion

namespace Obligations.Audit.ChoiceScopeReadings
open Subsidiary (Portion)
open ChoiceBalanceTransfer ChoicePartialPriority ChoiceInterveningCredit Consistency

variable (d e : Deal K P)

def sharedRange (face common : Nat) (r : Posting) : Option (Nat × Nat) :=
  let fixed := ChoiceEarmarkedPortion.range face d.amount e.amount common r
  let later := rangeAfter d e face r
  let low := max fixed.1 later.1
  let high := min fixed.2 later.2
  if low ≤ high then some (low,high) else none

def both (face common : Nat) (r : Posting) (x : Nat) : Prop :=
  let l := ledger d.buyer face d.amount r
  let size := min e.amount (l.holderLeft+l.retainedLeft)
  ChoiceEarmarkedPortion.survives (face-min d.amount face) (min e.amount face-common)
    (ChoiceEarmarkedPortion.creditOnRetained face d.amount r) x ∧
  ∃ p q, fits p (l.holderLeft+l.retainedLeft) l.holderLeft ∧
    fits q (l.holderLeft+l.retainedLeft) size ∧ size - p.covered [q] = x

theorem shared_exact (face : Nat) (p q : Portion) (first : fits p face (min d.amount face))
    (second : fits q face (min e.amount face)) (r : Posting) (x : Nat) :
    (∃ lo hi, sharedRange d e face (p.covered [q]) r = some (lo,hi) ∧ lo ≤ x ∧ x ≤ hi) ↔
      both d e face (p.covered [q]) r x := by
  unfold both
  dsimp only
  have old := ChoiceEarmarkedPortion.fixed_description d e face r p q first second x
  have newSize := range_exact d e face x r
  dsimp only at old newSize
  rw [← old,← newSize]
  let f := ChoiceEarmarkedPortion.range face d.amount e.amount (p.covered [q]) r
  let l := rangeAfter d e face r
  by_cases inside : max f.1 l.1 ≤ min f.2 l.2
  · have eq : sharedRange d e face (p.covered [q]) r = some (max f.1 l.1,min f.2 l.2) := if_pos inside
    rw [eq]
    constructor
    · rintro ⟨_,_,eq,low,high⟩
      cases eq
      exact ⟨⟨Nat.le_trans (Nat.le_max_left ..) low,Nat.le_trans high (Nat.min_le_left ..)⟩,
        Nat.le_trans (Nat.le_max_right ..) low,Nat.le_trans high (Nat.min_le_right ..)⟩
    · rintro ⟨⟨low,high⟩,lo,hi⟩
      exact ⟨_,_,rfl,Nat.max_le.mpr ⟨low,lo⟩,Nat.le_min.mpr ⟨high,hi⟩⟩
  · rw [show sharedRange d e face (p.covered [q]) r = none from if_neg inside]
    constructor
    · rintro ⟨_,_,eq,_⟩; contradiction
    · rintro ⟨⟨low,high⟩,lo,hi⟩
      exact (inside (Nat.le_trans (Nat.max_le.mpr ⟨low,lo⟩) (Nat.le_min.mpr ⟨high,hi⟩))).elim

theorem no_common_iff (face : Nat) (p q : Portion) (first : fits p face (min d.amount face))
    (second : fits q face (min e.amount face)) (r : Posting) :
    sharedRange d e face (p.covered [q]) r = none ↔ ¬ ∃ x, both d e face (p.covered [q]) r x := by
  constructor
  · rintro noneFound ⟨x,h⟩
    obtain ⟨_,_,eq,_,_⟩ := (shared_exact d e face p q first second r x).mpr h
    rw [noneFound] at eq
    contradiction
  · intro empty
    let f := ChoiceEarmarkedPortion.range face d.amount e.amount (p.covered [q]) r
    let l := rangeAfter d e face r
    by_cases h : max f.1 l.1 ≤ min f.2 l.2
    · exact False.elim (empty ⟨_,(shared_exact d e face p q first second r _).mp
        ⟨_,_,if_pos h,Nat.le_refl _,h⟩⟩)
    · exact if_neg h

/-- The two readings admit the same second purchaser's balance and use
the same posting witness, even if they identify different units. -/
theorem shared_transfers [DecidableEq K] [DecidableEq P]
    (a : Assessment (ChoiceOfferFamily.File P A) Unit) (ok : ChoicePartialHolders.consistent a d e)
    (face : Nat) (positive : 0 < face) (p q : Portion)
    (first : fits p face (min d.amount face)) (second : fits q face (min e.amount face))
    (r : Posting) (afterFirst : d.effective.before r.time = true) (beforeSecond : r.time.before e.effective = true)
    (x low high : Nat) (shared : sharedRange d e face (p.covered [q]) r = some (low,high))
    (lower : low ≤ x) (upper : x ≤ high) :
    let l := ledger d.buyer face d.amount r
    both d e face (p.covered [q]) r x ∧
      Composition.Witness ClaimTransferConsistency.model (posted a d face r) l ∧
      l.holderLeft + x + (l.retainedLeft-x) + l.discharged = face ∧
      (x = 0 ∨ Composition.Witness ClaimTransferConsistency.model
        (atTransfer a {e with amount := x} l.retainedLeft) ⟨e.buyer,x,l.retainedLeft-x,0,0⟩) := by
  have witnesses := (shared_exact d e face p q first second r x).mp ⟨low,high,shared,lower,upper⟩
  exact ⟨witnesses,ChoiceEarmarkedPortion.transfer a d e ok face positive r afterFirst beforeSecond p q
    first second x witnesses.1⟩

private def compareScopes (size : Nat) := sharedRange
  (⟨1,2,3,50,.ordinary,⟨7,0⟩⟩ : Deal Nat Nat) ⟨1,4,5,size,.ordinary,⟨9,0⟩⟩ 70

example : compareScopes 40 30 ⟨⟨8,0⟩,15,false⟩ = some (10,10) ∧
    compareScopes 40 30 ⟨⟨8,0⟩,15,true⟩ = some (0,5) ∧
    compareScopes 60 50 ⟨⟨8,0⟩,40,false⟩ = none := ⟨rfl,rfl,rfl⟩

end Obligations.Audit.ChoiceScopeReadings
