import Audit.BookCoupledComponents
namespace Obligations.Audit.BookCoupled
open BookFill
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {I J T : Type} {X Y : J → Type}
variable (tag : I → T) (key : (j : J) → I → Y j)
  (pass : (j : J) → Y j → X j → Nat → Prop)

def samples (m : Nat) :=
  ∀ i (qs : List (I × J)), qs.length ≤ m+1 →
    (∀ q ∈ qs, Joined (edge tag key pass) i q.1) →
    ∃ n ≤ m, ∀ q ∈ qs, ∃ x, pass q.2 (key q.2 q.1) x n

theorem limited (m : Nat) (law : rigid pass)
    (cap : ∀ i n, accepts key pass i n → n ≤ m) :
    coordinated tag key pass ↔ samples tag key pass m := by
  rw [linked tag key pass law]
  constructor
  · rintro ⟨n,g,h⟩ i qs _ a
    refine ⟨n i,cap _ _ (g i),fun q b => ?_⟩
    rw [joined_equal _ _ h (a q b)]
    exact g _ _
  intro h
  apply (components (edge tag key pass) (accepts key pass)).mpr
  intro i
  let members := {q : I × J // Joined (edge tag key pass) i q.1}
  let fail (n : Nat) (q : members) := ¬∃ x, pass q.val.2 (key q.val.2 q.val.1) x n
  obtain ⟨cs,le,t⟩ := BookBasis.chooseTests (upto m) fail
  obtain ⟨n,lim,g⟩ := h i (cs.map Subtype.val) (by rwa [List.length_map,← size]) (by
    intro j hit
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hit
    exact c.property)
  refine ⟨n,fun j p k => ?_⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨q,w,e⟩ := t n ((range_exact ..).mpr lim) ⟨⟨(j,k),p⟩,no⟩
  exact e (g _ (List.mem_map.mpr ⟨q,w,rfl⟩))

theorem interval_test (law : rigid pass) (low high : I → Nat)
    (shape : ∀ i n, accepts key pass i n ↔ low i ≤ n ∧ n ≤ high i) :
    coordinated tag key pass ↔ overlaps (edge tag key pass) low high := by
  rw [linked tag key pass law,← intervals_exact]
  simp only [shape]

end Obligations.Audit.BookCoupled
