import Audit.BookSemanticTests
namespace Obligations.Audit.BookVariable
open BookBeneficiary
open IndependentGuarantee.BeneficiaryLiability (Shares)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def step (p q : Point) :=
  p.reimbursed ≤ q.reimbursed ∧ p.attributable ≤ q.attributable ∧
  q.attributable - p.attributable ≤ q.reimbursed - p.reimbursed

instance (p q : Point) : Decidable (step p q) := by unfold step; infer_instance

/-- Last observed point, or rejection at the first inadmissible change. -/
def scan (p : Point) : List Point → Option Point
  | [] => some p
  | q::xs => if step p q then scan q xs else none

theorem trans (p q r : Point) (a : step p q) (b : step q r) : step p r := by
  unfold step at *
  omega

theorem pair (p q : Point) (h : step p q) : fits p q ∧ fits q p := by
  unfold fits step at *
  omega

theorem chain (p : Point) (xs : List Point) (last : Point)
    (h : scan p xs = some last) :
    last ∈ p::xs ∧ (∀ r ∈ p::xs, step p r ∧ step r last) ∧ compatible (p::xs) := by
  induction xs generalizing p with
  | nil =>
    simp [scan] at h
    subst last
    simp [step,compatible,fits]
  | cons q xs ih =>
    rw [scan] at h
    split at h
    · next pq =>
      obtain ⟨member,bounds,comp⟩ := ih q h
      have reach (r : Point) (m : r ∈ q::xs) := trans p q r pq (bounds r m).1
      refine ⟨List.mem_cons_of_mem _ member,?_,?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | m
        · exact ⟨by simp [step],reach _ member⟩
        exact ⟨reach _ m,(bounds _ m).2⟩
      · intro a ha b hb
        rcases List.mem_cons.mp ha with rfl | ma <;> rcases List.mem_cons.mp hb with rfl | mb
        · simp [fits]
        · exact (pair _ _ (reach _ mb)).1
        · exact (pair _ _ (reach _ ma)).2
        · exact comp _ ma _ mb
    · contradiction
end Obligations.Audit.BookVariable
