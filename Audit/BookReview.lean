import Obligations.ChoiceRuling
import Audit.ChoiceCalendarOrder

namespace Obligations.Audit.BookReview
open ChoiceTiming ChoiceOfPerformance PerformanceTerm ChoiceCalendarOrder Consistency
variable {P : Type} [DecidableEq P]

def moves {α : Type} (pre : List α) : List α → List (List α)
  | [] => []
  | v :: tail => (v :: (pre ++ tail)) :: moves (pre ++ [v]) tail

theorem moves_exact {α : Type} (pre rows trial : List α) :
    trial ∈ moves pre rows ↔
      ∃ l v r, rows = l ++ v :: r ∧ trial = v :: (pre ++ l ++ r) := by
  induction rows generalizing pre with
  | nil =>
    simp [moves]
    intro l
    cases l <;> simp
  | cons x xs ih =>
    rw [moves,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨l,v,r,rfl,rfl⟩)
      · exact ⟨[],x,xs,rfl,by simp⟩
      · exact ⟨x :: l,v,r,rfl,by simp [List.append_assoc]⟩
    · rintro ⟨l,v,r,h,rfl⟩
      cases l with
      | nil =>
        cases h
        exact Or.inl (by simp)
      | cons y ys =>
        cases h
        exact Or.inr ⟨ys,v,r,rfl,by simp [List.append_assoc]⟩

abbrev Pick (P : Type) := Option (Nat × P)
variable (a : ChoiceOfPerformance.Alternative P) [DecidablePred a.available]
  (limit : Deadline a.holder) (cal : Calendar) (formed cut : Nat) (events : List (Event P))

def value := (electionAsOf a limit cal formed cut events).map (fun e => (e.day,e.selected))
def picks := (events :: moves [] events).map (value a limit cal formed cut)

theorem present : value a limit cal formed cut events ∈ picks a limit cal formed cut events :=
  List.Mem.head _

theorem picks_some (day : Nat) (p : P) :
    some (day,p) ∈ picks a limit cal formed cut events ↔
    ∃ e, earliest a limit cal formed cut events e ∧ e.day = day ∧ e.selected = p := by
  unfold picks
  rw [List.mem_map]
  constructor
  · rintro ⟨trial,mem,eq⟩
    unfold value at eq
    cases h : electionAsOf a limit cal formed cut trial with
    | none => simp [h] at eq
    | some e =>
      simp [h] at eq
      refine ⟨e,?_,eq⟩
      rcases List.mem_cons.mp mem with rfl|m
      · exact chosen_first _ _ _ _ _ _ _ h
      · obtain ⟨l,v,r,split,same⟩ := (moves_exact ..).mp m
        simp at same
        subst trial
        exact (earliest_iff_replay ..).mpr ⟨l,v,r,split,h⟩
  · rintro ⟨e,early,rfl,rfl⟩
    obtain ⟨l,v,r,split,h⟩ := (earliest_iff_replay ..).mp early
    exact ⟨v :: (l ++ r),List.mem_cons_of_mem _ ((moves_exact ..).mpr
      ⟨l,v,r,split,by simp⟩),by simp [value,h]⟩

private theorem mem_append {α : Type} (x : α) (l r : List α) :
    x ∈ l ++ r ↔ x ∈ l ∨ x ∈ r := by
  induction l with
  | nil => simp
  | cons y ys ih => simp [ih,or_assoc]

theorem picks_none :
    none ∈ picks a limit cal formed cut events ↔
    ∀ e, ¬ recorded a limit cal formed cut events e := by
  constructor
  · intro mem
    obtain ⟨trial,entry,empty⟩ := List.mem_map.mp mem
    have no : electionAsOf a limit cal formed cut trial = none := by
      cases h : electionAsOf a limit cal formed cut trial <;> simp_all [value]
    have stop := (no_election_iff ..).mp no
    rcases List.mem_cons.mp entry with rfl|m
    · exact stop
    obtain ⟨l,v,r,rfl,eq⟩ := (moves_exact ..).mp m
    rintro e ⟨x,h,yes⟩
    exact stop e ⟨x,by rw [eq]; simp [mem_append,or_left_comm,or_assoc,or_comm] at h ⊢; exact h,yes⟩
  · intro no
    have h := present a limit cal formed cut events
    rw [value,(no_election_iff ..).mpr no] at h
    exact h

theorem registered_pick (day : Nat) (p : P) (known : Surety.Moment) :
    some (day,p) ∈ picks a limit cal formed cut events ↔
    ∃ e, earliest a limit cal formed cut events e ∧ e.day = day ∧
      Composition.Witness (ChoiceConsistency.alternative P)
        (ElectionDeclaration.assessment a e.priorStage e.initiative e.selected ⟨day,0⟩ known) (some p) := by
  simp only [picks_some,declaration_exact,Option.some.injEq]
  simp [eq_comm]

theorem invariant (other : List (Event P)) (same : ∀ v, v ∈ events ↔ v ∈ other) (x : Pick P) :
    x ∈ picks a limit cal formed cut events ↔ x ∈ picks a limit cal formed cut other := by
  cases x with
  | none => simp only [picks_none,recorded,same]
  | some pair =>
    cases pair
    simp only [picks_some,earliest,recorded,same]

end Obligations.Audit.BookReview
