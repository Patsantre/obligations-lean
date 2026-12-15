import Audit.BookPayersPortions
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]

theorem distribute (is : List K) (rs : List (Row K)) (d : distinct is)
    (target : Reimburser → K → Nat) (ok : ∀ w, part is (paidBy rs w) (target w)) :
    ∃ ps, accounts is rs ps ∧ ∀ w, received ps w = target w := by
  induction rs generalizing target with
  | nil =>
    refine ⟨[],⟨rfl,by simp⟩,?_⟩
    intro w
    funext k
    change 0 = target w k
    by_cases m : k ∈ is
    · have z : sum (target w) is = 0 := (ok w).1
      have := apart is k d m (target w)
      omega
    exact ((ok w).2 _ m).symm
  | cons r rs ih =>
    let g := fill (target r.payer) is r.amount
    have eq := (ok r.payer).1
    rw [payment,if_pos rfl] at eq
    have enough : r.amount ≤ sum (target r.payer) is := by omega
    obtain ⟨total,bound,out⟩ := fill_ok _ _ _ d enough
    let rest := fun w k => if r.payer = w then target w k - g k else target w k
    have next : ∀ w, part is (paidBy rs w) (rest w) := by
      intro w
      obtain ⟨z,o⟩ := ok w
      rw [payment] at z
      by_cases h : r.payer = w
      · subst w
        constructor
        · have a := sub is (target r.payer) g (fun k _ => bound k)
          have b : sum g is = r.amount := total
          simp [rest]
          omega
        intro k m
        simp [rest,o k m]
      simp [rest,h] at z ⊢
      exact ⟨z,o⟩
    obtain ⟨ps,⟨rows,valid⟩,e⟩ := ih rest next
    refine ⟨⟨r,g⟩::ps,⟨by simp [rows],?_⟩,?_⟩
    · intro p m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨total,out⟩
      exact valid _ m
    intro w
    funext k
    rw [receipt,e]
    by_cases h : r.payer = w
    · subst w
      simp [rest]
      exact Nat.add_sub_of_le (bound k)
    simp [rest,h]

end Obligations.Audit.BookPayers
