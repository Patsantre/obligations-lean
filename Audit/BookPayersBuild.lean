import Audit.BookPayersLinked
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (t : Moment)


def tranche (r : Row K) (n : Nat) :=
  if r.payer = .principal then min n r.amount else 0

def assign (target : Moment → Nat) : List (Row K) → Nat → List (Slice K)
  | [],_ => []
  | r::rs,n =>
    let x := tranche r (target r.atTime - n)
    (r,x)::assign target rs (n+x)

def funded (zs : List (Slice K)) := small zs ∧
  ∀ z ∈ zs, z.2 > 0 → z.1.payer = .principal

theorem built (target : Moment → Nat) (rs : List (Row K)) (n : Nat) :
    (assign target rs n).map Prod.fst = rs ∧ funded (assign target rs n) := by
  induction rs generalizing n with
  | nil => simp [assign,funded,small]
  | cons r rs ih =>
    let x := tranche r (target r.atTime-n)
    obtain ⟨eq,u,v⟩ := ih (n+x)
    rw [assign]
    refine ⟨by rw [List.map_cons,eq],?_,?_⟩
    · intro a m
      rcases List.mem_cons.mp m with rfl|m
      · simp [tranche];split <;> omega
      exact u _ m
    intro a m
    rcases List.mem_cons.mp m with rfl|m
    · simp [tranche];split <;> simp_all
    exact v _ m

theorem delta (r : Slice K) (a b n : Nat) (ok : r.2 ≤ r.1.amount)
    (who : r.2 > 0 → r.1.payer = .principal) (le : a ≤ b)
    (enough : a+r.2 ≤ n) (room : b ≤ n) :
    a+r.2 ≤ b + tranche r.1 (n-b) ∧ b + tranche r.1 (n-b) ≤ n := by
  unfold tranche
  split
  · omega
  have z : r.2 = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro p;exact (by assumption : ¬r.1.payer = .principal) (who p)
  omega

theorem monotoneSeen (zs : List (Slice K)) (a b : Moment)
    (le : b.before a = false) : seen zs a ≤ seen zs b := by
  induction zs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    cases e : a.before r.1.atTime with
    | false =>
      simpa [seen,e,DatedObservations.le_trans e le] using Nat.add_le_add_left ih r.2
    | true => simp [seen,e] at ih ⊢;split <;> omega

end Obligations.Audit.BookPayers
