import Audit.CapitalSweep

namespace Obligations.Audit.CapitalOrder
open IndependentGuarantee Variation CapitalSweep DatedObservations
variable {K P : Type}

def Sequence (t : Moment) : List (Outlay K P) → Prop
  | [] => True
  | l :: ls => t.before l.atTime = false ∧ (∀ x ∈ ls, l.atTime.before x.atTime = true) ∧ Sequence t ls

theorem mem_insert (x l : Outlay K P) (ls : List (Outlay K P)) :
    x ∈ insertOutlay l ls ↔ x = l ∨ x ∈ ls := by
  induction ls with
  | nil => simp [insertOutlay]
  | cons a xs ih =>
    rw [insertOutlay]
    split <;> simp [ih,or_left_comm]

theorem insert (l : Outlay K P) (ls : List (Outlay K P)) (t : Moment) (ord : Sequence t ls)
    (visible : t.before l.atTime = false) (fresh : ∀ x ∈ ls, x.atTime ≠ l.atTime) :
    Sequence t (insertOutlay l ls) := by
  induction ls with
  | nil => exact ⟨visible,by simp,trivial⟩
  | cons a xs ih =>
    rw [insertOutlay]
    split
    · rename_i e
      refine ⟨visible,?_,ord⟩
      intro x m
      rcases List.mem_cons.mp m with rfl | m
      · exact e
      have later := ord.2.1 x m
      simp [Surety.Moment.before] at e later ⊢
      omega
    · rename_i e
      refine ⟨ord.1,?_,ih ord.2.2 (fun x m => fresh x (.tail _ m))⟩
      intro x m
      rcases (mem_insert ..).mp m with rfl | m
      · have ne := fresh a (.head _)
        cases x with
        | mk time _ _ =>
          cases a with
          | mk first _ _ =>
            cases time
            cases first
            simp [Surety.Moment.before] at ne e ⊢
            omega
      exact ord.2.1 x m

theorem passed {α β : Type} {x : Except Error α} {f : α → Except Error β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,h⟩

theorem invariant {α β : Type} (inv : β → Prop) {xs : List α}
    {step : α → β → Except Error (ForInStep β)} {init out : β}
    (run : List.forIn.loop step xs init = .ok out) (start : inv init)
    (preserve : ∀ x a b, inv a → step x a = .ok b → inv (match b with
      | .yield z | .done z => z)) : inv out := by
  induction xs generalizing init with
  | nil =>
    change Except.ok _ = _ at run
    cases run
    exact start
  | cons x xs ih =>
    rw [List.forIn.loop] at run
    cases e : step x init with
    | error err => rw [e] at run; contradiction
    | ok b =>
      have next := preserve x init b start e
      rw [e] at run
      cases b with
      | done z =>
        change Except.ok _ = _ at run
        cases run
        exact next
      | yield z => exact ih run next

variable [DecidableEq K] [DecidableEq P]
theorem sorted (f : File K P) (s : State K P) (m : Recourse K P) (t : Moment)
    (ls : List (Outlay K P)) (h : f.outlays s m t = .ok ls) : Sequence t ls := by
  unfold File.outlays at h
  replace h := passed h
  rcases h with ⟨ys,run,h⟩
  change Except.ok _ = _ at h
  cases h
  refine invariant (Sequence t) run trivial ?_
  rintro ⟨r,c⟩ acc b ord step
  dsimp only at step
  split at step
  case inr =>
    change Except.ok _ = _ at step
    cases step
    exact ord
  split at step
  all_goals
    try split at step
    all_goals try contradiction
  all_goals
    repeat' first
      | (change Except.ok _ = _ at step; cases step; exact ord)
      | contradiction
      | (replace step := passed step; rcases step with ⟨_,_,step⟩)
      | split at step
  all_goals
    change Except.ok _ = _ at step
    cases step
    apply insert _ _ _ ord
    · simp [byTime] at *
      assumption
    · intro x mem eq
      simp [List.any_eq_true] at *
      first | contradiction | solve_by_elim
end Obligations.Audit.CapitalOrder
