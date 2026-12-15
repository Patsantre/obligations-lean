import Audit.BookEliminateIntegration
namespace Obligations.Audit.BookCoupled
open BookFill
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {I J T : Type} {X Y : J → Type}
variable (tag : I → T) (key : (j : J) → I → Y j)
  (pass : (j : J) → Y j → X j → Nat → Prop)

def neutral (j : J) (y : Y j) := ∃ x, ∀ n, pass j y x n

def rigid := ∀ j y x a b, pass j y x a → pass j y x b → a ≠ b → ∀ n, pass j y x n

def edge (i k : I) := tag i = tag k ∨ ∃ j, key j i = key j k ∧ ¬neutral pass j (key j i)

def accepts (i : I) (n : Nat) := ∀ j, ∃ x, pass j (key j i) x n

def coordinated :=
  ∃ (n : I → Nat) (ans : (j : J) → I → X j),
    (∀ i k, tag i = tag k → n i = n k) ∧
    (∀ j i k, key j i = key j k → ans j i = ans j k) ∧
    ∀ i j, pass j (key j i) (ans j i) (n i)

theorem reusable (n : I → Nat) (ok : ∀ i, accepts key pass i (n i))
    (same : ∀ i k, edge tag key pass i k → n i = n k) (j : J) (i : I) :
    ∃ x, ∀ k, key j k = key j i → pass j (key j k) x (n k) := by
  by_cases h : neutral pass j (key j i)
  · obtain ⟨x,g⟩ := h
    exact ⟨x,fun k e => by rw [e]; exact g _⟩
  obtain ⟨x,g⟩ := ok i j
  refine ⟨x,fun k e => ?_⟩
  rw [e,← same i k (.inr ⟨j,e.symm,h⟩)]
  exact g

theorem linked (law : rigid pass) :
    coordinated tag key pass ↔ ∃ n : I → Nat, (∀ i, accepts key pass i (n i)) ∧
      ∀ i k, edge tag key pass i k → n i = n k := by
  constructor
  · rintro ⟨n,ans,t,s,h⟩
    refine ⟨n,fun i j => ⟨_,h i j⟩,?_⟩
    rintro i k (e|⟨j,e,f⟩)
    · exact t _ _ e
    have g := h k j
    rw [← e,← s j i k e] at g
    exact Classical.byContradiction fun ne => f ⟨_,law _ _ _ _ _ (h i j) g ne⟩
  rintro ⟨n,ok,same⟩
  let avail (j : J) (y : Y j) := ∃ x, ∀ k, key j k = y → pass j (key j k) x (n k)
  have hit (j i) : avail j (key j i) := reusable tag key pass n ok same j i
  refine ⟨n,fun j i => (hit j i).choose,fun i k h => same _ _ (.inl h),?_,
    fun i j => (hit j i).choose_spec i rfl⟩
  intro j i k e
  exact (show ∀ y z, ∀ a : avail j y, ∀ b : avail j z, y = z → a.choose = b.choose from
    by rintro y z a b rfl; rfl) _ _ _ _ e

end Obligations.Audit.BookCoupled
