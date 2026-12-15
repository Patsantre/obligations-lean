import Audit.BookRecourseCutsComplete
import Audit.BookPriorityClaimTests
namespace Obligations.Audit.BookCreditorCuts
open PluralObligation SolidaryCreditors BookPriorityClaim
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n face : Nat}

variable (t : Terms n) (ds : List (Demand n)) (h : Nat)

theorem truncate (k : Nat) (le : k ≤ h) :
    cutoff t k ds = min k (cutoff t h ds) := by
  have v := limit t ds k
  by_cases e : cutoff t h ds < k
  · have a := ((before t ds h _ (limit t ds h)).mp (Nat.le_refl _)).resolve_left (by omega)
    have u := (before t ds k _ (Nat.le_of_lt e)).mpr (.inr a)
    have b := ((before t ds k _ v).mp (Nat.le_refl _)).resolve_left (by omega)
    have w := (before t ds h _ (Nat.le_trans v le)).mpr (.inr b)
    omega
  by_cases eq : cutoff t k ds = k
  · omega
  have b := ((before t ds k _ v).mp (Nat.le_refl _)).resolve_left (by omega)
  have w := (before t ds h _ (Nat.le_trans v le)).mpr (.inr b)
  omega

def candidates (pool : List (Demand n)) (day : Nat) :=
  day :: pool.map fun d => d.delivery.day.getD day

theorem candidate (pool : List (Demand n)) (sub : ∀ d ∈ ds, d ∈ pool) :
    cutoff t h ds ∈ candidates pool h := by
  induction ds with
  | nil => exact (List.mem_cons_self _ _)
  | cons d ds ih =>
    have m := ih fun x e => sub x (List.mem_cons_of_mem _ e)
    rw [cutoff]
    split
    · by_cases le : d.delivery.day.getD h ≤ cutoff t h ds
      · rw [Nat.min_eq_left le]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d,sub _ (List.mem_cons_self _ _),rfl⟩)
      rw [Nat.min_eq_right (by omega)]
      exact m
    exact m

def lower (n k : Nat) : List (Observation n) :=
  if k = 0 then [] else [⟨k-1,.free⟩]

theorem lowerExact (k : Nat) (le : k ≤ h) :
    (∀ o ∈ lower n k, direction t ds o.day = o.route) ↔ k ≤ cutoff t h ds := by
  by_cases z : k = 0
  · simp [lower,z]
  simp [lower,z]
  rw [free_iff]
  have v := before t ds h (k-1) (by omega)
  rw [or_iff_right (show h ≠ k-1 by omega)] at v
  rw [← v]
  omega

end Obligations.Audit.BookCreditorCuts
