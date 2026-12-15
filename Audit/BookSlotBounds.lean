import Audit.BookReviewFile
namespace Obligations.Audit.BookSlot
open ChoiceOfPerformance ChoiceTiming PerformanceTerm Consistency Composition

structure Span where
  lo : Nat
  hi : Nat
  ordered : lo ≤ hi

structure Row (P : Type) where
  span : Span
  event : Event P

variable {P : Type} {a : ChoiceOfPerformance.Alternative P}

structure Entry (a : ChoiceOfPerformance.Alternative P) where
  span : Span
  pick : Election a

def viable (xs : List (Entry a)) (x : Entry a) :=
  x ∈ xs ∧ ∀ y ∈ xs, x.pick.day < y.pick.day ∨
    (x.pick.day = y.pick.day ∧ x.span.lo ≤ y.span.hi)

def legalClock (xs : List (Entry a)) (time : Entry a → Nat) :=
  ∀ y ∈ xs, y.span.lo ≤ time y ∧ time y ≤ y.span.hi

def leads (xs : List (Entry a)) (x : Entry a) (time : Entry a → Nat) :=
  x ∈ xs ∧ ∀ y ∈ xs, x.pick.day < y.pick.day ∨
    (x.pick.day = y.pick.day ∧ time x ≤ time y)

def clamp (n : Nat) (y : Entry a) := max y.span.lo (min y.span.hi n)

theorem possible (xs : List (Entry a)) (x : Entry a) :
    viable xs x ↔ ∃ time, legalClock xs time ∧ leads xs x time := by
  constructor
  · rintro ⟨mem,h⟩
    refine ⟨clamp x.span.lo,?_,mem,?_⟩
    · intro y _
      have := y.span.ordered
      unfold clamp
      omega
    intro y hy
    specialize h y hy
    unfold clamp
    omega
  rintro ⟨time,v,mem,h⟩
  refine ⟨mem,fun y hy => ?_⟩
  have l := v x mem
  have r := v y hy
  specialize h y hy
  omega

def winners (xs : List (Entry a)) :=
  xs.filter fun x => xs.all fun y => decide (x.pick.day < y.pick.day ∨
    (x.pick.day = y.pick.day ∧ x.span.lo ≤ y.span.hi))

theorem mem_winners (xs : List (Entry a)) (x : Entry a) :
    x ∈ winners xs ↔ viable xs x := by
  simp [winners,List.mem_filter,List.all_eq_true,viable]

theorem minimum (xs : List (Entry a)) (ne : xs ≠ []) (time : Entry a → Nat) :
    ∃ x, leads xs x time := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases empty : ys = []
    · subst ys; exact ⟨y,by simp [leads]⟩
    obtain ⟨x,h,g⟩ := ih empty
    by_cases first : y.pick.day < x.pick.day ∨ (y.pick.day = x.pick.day ∧ time y ≤ time x)
    · refine ⟨y,List.mem_cons_self ..,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · omega
      specialize g z m
      omega
    refine ⟨x,List.mem_cons_of_mem _ h,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|m
    · omega
    exact g z m

theorem empty_iff (xs : List (Entry a)) : winners xs = [] ↔ xs = [] := by
  constructor
  · intro h
    by_cases ne : xs = []
    · exact ne
    obtain ⟨x,k⟩ := minimum xs ne (fun y => y.span.lo)
    have m := (mem_winners xs x).mpr ((possible xs x).mpr
      ⟨_,fun y _ => ⟨Nat.le_refl _,y.span.ordered⟩,k⟩)
    rw [h] at m
    contradiction
  rintro rfl; rfl

end Obligations.Audit.BookSlot
