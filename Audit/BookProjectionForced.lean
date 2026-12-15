import Audit.BookProjectionPatterns
namespace Obligations.Audit.BookProjection
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookBasis
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {K : Type} {V : K → Type}

variable (ps : List (Report K V))

def uniqueAt (k : K) := ∀ o u, describes ps o → describes ps u → o k = u k

def fixedAt (k : K) [DecidableEq (V k)] :=
  match values ps k with
  | [] => true
  | none::_ => false
  | some v::rest => rest.all fun x => x == some v

theorem fixed_iff (k : K) [DecidableEq (V k)] :
    fixedAt ps k = true ↔ ∀ x ∈ values ps k, ∀ y ∈ values ps k, x = y ∧ x ≠ none := by
  unfold fixedAt
  cases values ps k with
  | nil => simp
  | cons x rest =>
    cases x with
    | none =>
      constructor
      · intro e; contradiction
      · intro h; exact ((h _ (.head _) _ (.head _)).2 rfl).elim
    | some v =>
      have one (x : Option (V k)) (m : x ∈ some v :: rest)
          (h : ∀ x ∈ rest, x = some v) : x = some v := by
        rcases List.mem_cons.mp m with a|a
        · exact a
        exact h x a
      simp only [List.all_eq_true,beq_iff_eq]
      constructor
      · intro h x m y n
        rw [one x m h,one y n h]
        simp
      exact fun h x m => (h x (.tail _ m) _ (.head _)).1

theorem uniqueness (full : Nonempty (Outcome K V)) (k : K) [DecidableEq (V k)] :
    uniqueAt ps k ↔ Subsingleton (V k) ∨ fixedAt ps k = true := by
  constructor
  · intro h
    by_cases free : none ∈ values ps k
    · left
      constructor
      intro v w
      obtain ⟨o,l,rfl⟩ := (value_exact ps full k v).mpr (.inl free)
      obtain ⟨u,r,rfl⟩ := (value_exact ps full k w).mpr (.inl free)
      exact h o u l r
    right
    apply (fixed_iff ps k).mpr
    rintro (_|v) m (_|w) n
    · contradiction
    · contradiction
    · contradiction
    obtain ⟨o,l,rfl⟩ := (value_exact ps full k v).mpr (.inr m)
    obtain ⟨u,r,rfl⟩ := (value_exact ps full k w).mpr (.inr n)
    exact ⟨congrArg some (h o u l r),by simp⟩
  rintro (one|fix) o u ⟨f,m,l⟩ ⟨g,n,r⟩
  · exact one.elim _ _
  obtain ⟨eq,someVal⟩ := (fixed_iff ps k).mp fix _ (List.mem_map.mpr ⟨f,m,rfl⟩)
    _ (List.mem_map.mpr ⟨g,n,rfl⟩)
  change f k = g k at eq
  change f k ≠ none at someVal
  cases e : f k with
  | none => contradiction
  | some x => exact (l k x e).trans (r k x (eq.symm.trans e)).symm

end Obligations.Audit.BookProjection
