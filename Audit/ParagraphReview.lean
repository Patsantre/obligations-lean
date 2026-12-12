import Audit.Paragraphs

namespace Obligations.Audit.ParagraphReview
open Consistency Paragraphs

private def indices : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (indices n).map Fin.succ

private theorem indices_cover (i : Fin n) : i ∈ indices n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases (.head _) (fun j => ?_) i
    exact .tail _ (List.mem_map_of_mem _ (ih j))

private def chapters : List Chapter := [.notion,.performance,.security,.succession,.liability,.termination]

def paragraphs : List Paragraph :=
  chapters.bind (fun c => (indices (count c)).map (fun i => ⟨c,i⟩))

theorem covers (p : Paragraph) : p ∈ paragraphs := by
  obtain ⟨c,i⟩ := p
  apply (Composition.member_bind ..).mpr
  exact ⟨c,by cases c <;> simp [chapters,List.mem_cons],List.mem_map.mpr ⟨i,indices_cover i,rfl⟩⟩

example : paragraphs.length = 105 := rfl

/-- Отсутствие предметной проверки оставляет кандидат в верхней границе.
Отрицательный ответ исключает только этот кандидат. -/
def confirmed (candidates : List O) (check : O → Paragraph → Option Bool) :=
  candidates.filter (fun o => paragraphs.all (fun p => check o p == some true))

def remaining (candidates : List O) (check : O → Paragraph → Option Bool) :=
  candidates.filter (fun o => paragraphs.all (fun p => check o p != some false))

def unresolved (check : O → Paragraph → Option Bool) (o : O) :=
  paragraphs.filter (fun p => (check o p).isNone)

theorem unresolved_exact (check : O → Paragraph → Option Bool) (o : O) (p : Paragraph) :
    p ∈ unresolved check o ↔ check o p = none := by
  simp [unresolved,List.mem_filter,covers,Option.isNone]
  cases check o p <;> simp

private theorem confirmed_exact (xs : List O) (check : O → Paragraph → Option Bool) (o : O) :
    o ∈ confirmed xs check ↔ o ∈ xs ∧ ∀ p, check o p = some true := by
  simp [confirmed,List.mem_filter,List.all_eq_true,covers]

theorem remaining_exact (xs : List O) (check : O → Paragraph → Option Bool) (o : O) :
    o ∈ remaining xs check ↔ o ∈ xs ∧ ∀ p, check o p ≠ some false := by
  simp [remaining,List.mem_filter,List.all_eq_true,covers]

theorem pending_iff (xs : List O) (check : O → Paragraph → Option Bool) (o : O)
    (live : o ∈ remaining xs check) :
    o ∉ confirmed xs check ↔ ∃ p, p ∈ unresolved check o := by
  obtain ⟨mem,ok⟩ := (remaining_exact ..).mp live
  rw [confirmed_exact]
  constructor
  · intro missing
    obtain ⟨p,h⟩ := Classical.not_forall.mp (fun all => missing ⟨mem,all⟩)
    refine ⟨p,(unresolved_exact ..).mpr ?_⟩
    cases eq : check o p with
    | none => rfl
    | some b => cases b <;> first | exact False.elim (ok p eq) | exact False.elim (h eq)
  · rintro ⟨p,gap⟩ ⟨_,all⟩
    have := (unresolved_exact ..).mp gap
    rw [all] at this
    contradiction

/-- Проверки с положительным и отрицательным ответами обоснованы отдельно.
Полнота списка нужна для переноса отрицательного результата на всё дело. -/
theorem confirmed_witness (parts : Paragraph → Family.Part H R O)
    (domain : Assessment H R → Prop) (possible : Assessment H R → O → Prop)
    (a : Assessment H R) (xs : List O) (check : O → Paragraph → Option Bool)
    (feasible : ∀ o ∈ xs, possible a o)
    (pass : ∀ o ∈ xs, ∀ p, check o p = some true → (parts p).applies a →
      Composition.Witness (parts p).localModel ((parts p).inputs a) ((parts p).outcome o))
    (h : o ∈ confirmed xs check) : Composition.Witness (Family.model parts domain possible) a o := by
  obtain ⟨mem,all⟩ := (confirmed_exact ..).mp h
  exact (Family.witness_iff ..).mpr ⟨feasible o mem,fun p => pass o mem p (all p)⟩

theorem witness_remaining (parts : Paragraph → Family.Part H R O)
    (domain : Assessment H R → Prop) (possible : Assessment H R → O → Prop)
    (a : Assessment H R) (xs : List O) (check : O → Paragraph → Option Bool)
    (coversOutcomes : ∀ o, possible a o → o ∈ xs)
    (fail : ∀ o ∈ xs, ∀ p, check o p = some false → (parts p).applies a ∧
      ¬ Composition.Witness (parts p).localModel ((parts p).inputs a) ((parts p).outcome o))
    (h : Composition.Witness (Family.model parts domain possible) a o) : o ∈ remaining xs check := by
  obtain ⟨ok,all⟩ := (Family.witness_iff ..).mp h
  have mem := coversOutcomes o ok
  refine (remaining_exact ..).mpr ⟨mem,fun p bad => ?_⟩
  obtain ⟨active,no⟩ := fail o mem p bad
  exact no (all p active)

/-- Две записи реестра отсылают к одной модели выбора. В частичной сверке
остальные параграфы сохраняют статус непроверенных. -/
def selectionReview [DecidableEq P] (fixed candidate : Option P) : Paragraph → Option Bool
  | ⟨.notion,⟨3,_⟩⟩ | ⟨.performance,⟨15,_⟩⟩ => some (candidate == fixed)
  | _ => none

theorem selection_check [DecidableEq P] (a : Assessment (ChoiceConsistency.Declaration P) Unit)
    (w : Composition.Witness (ChoiceConsistency.alternative P) a fixed) (candidate : Option P)
    (p : Paragraph) (b : Bool) (checked : selectionReview fixed candidate p = some b) :
    Specializes (ChoiceConsistency.alternative P) (entry p).statement ∧
      (b = true ↔ Composition.Witness (ChoiceConsistency.alternative P) a candidate) := by
  have unique (other : Option P) (h : Composition.Witness (ChoiceConsistency.alternative P) a other) :
      other = fixed := by
    rcases w.1 with ⟨ok,rfl⟩ | ⟨no,rfl⟩ <;> rcases h.1 with ⟨ok',eq⟩ | ⟨no',eq⟩ <;>
      first | exact eq | contradiction
  unfold selectionReview at checked
  split at checked
  all_goals first | contradiction | skip
  all_goals
    cases checked
    refine ⟨.typeArg P .direct,?_⟩
    simp only [beq_iff_eq]
    exact ⟨fun eq => eq ▸ w,fun h => unique _ h⟩

private def twoThings : List (Option Bool) := [none,some false,some true]
#guard confirmed twoThings (selectionReview (some false)) == []
#guard remaining twoThings (selectionReview (some false)) == [some false]
#guard (unresolved (selectionReview (some false)) (some false)).length == 103

end Obligations.Audit.ParagraphReview
