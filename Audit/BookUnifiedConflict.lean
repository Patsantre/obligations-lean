import Audit.BookUnifiedComplete
namespace Obligations.Audit.BookUnified
open BookBeneficiary BookCashBankTests BookBankGap
open PersonalLiquidationConsistency (Sequence)
open IndependentGuarantee.BeneficiaryLiability (Shares)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def defect (xs : List Point) :=
  (∃ r ∈ xs, 420 < r.reimbursed) ∨
    ∃ a ∈ anchors 450 50 xs, ∃ b ∈ anchors 450 50 xs,
      b.attributable + (a.reimbursed - b.reimbursed) < a.attributable

theorem detects (xs : List Point) :
    solutions xs = [] ↔ defect xs := by
  rw [impossible .author false false false false .deathFirst,complete]
  apply Iff.intro
  · intro no
    apply Classical.byContradiction
    intro good
    apply no
    constructor
    · intro r hr
      exact Nat.le_of_not_gt fun bad => good (.inl ⟨r,hr,bad⟩)
    · intro a ha b hb
      exact Nat.le_of_not_gt fun bad => good (.inr ⟨a,ha,b,hb,bad⟩)
  · rintro (⟨r,hr,bad⟩ | ⟨a,ha,b,hb,bad⟩) v
    · exact Nat.not_lt_of_ge (v.1 r hr) bad
    · exact Nat.not_lt_of_ge (v.2 a ha b hb) bad

def lateRows (xs : List Point) := xs.filter fun r => decide (420 < r.reimbursed)

def conflicts (xs : List Point) :=
  let ys := anchors 450 50 xs
  (ys.bind fun a => ys.map (fun b => (a,b))).filter fun p =>
    decide (p.2.attributable + (p.1.reimbursed - p.2.reimbursed) < p.1.attributable)

theorem report (xs : List Point) :
    solutions xs = [] ↔ (∃ r, r ∈ lateRows xs) ∨ ∃ p, p ∈ conflicts xs := by
  rw [detects]
  simp only [lateRows,conflicts,List.mem_filter,decide_eq_true_eq,
    Consistency.Composition.member_bind,List.mem_map,defect]
  apply or_congr_right
  constructor
  · rintro ⟨a,ha,b,hb,lt⟩
    exact ⟨(a,b),⟨a,ha,b,hb,rfl⟩,lt⟩
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,lt⟩
    exact ⟨a,ha,b,hb,lt⟩
end Obligations.Audit.BookUnified
