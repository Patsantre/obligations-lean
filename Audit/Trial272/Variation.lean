import Audit.Trial272.Kernel

/-!
Для каждого кода требуется пара допустимых входов с той же трактовкой и
единственным изменением в фактах или границе времени. Отличие решений
свидетельствуется строкой, которая во второй ведомости отсутствует.
Перестановка строк и их повторение сами по себе не дают различия.
-/
namespace Obligations.Audit.Trial272

namespace Trial
def values (a : Input) : List Nat :=
  a.cut.day :: a.cut.withinDay :: a.knownThrough.day :: a.knownThrough.withinDay :: a.history.2

def differences : List Nat → List Nat → Nat
  | [], [] => 0
  | v::vs, u::us => bit (v != u) + differences vs us
  | _, _ => 2

def exclusive (x y : Outcomes) : Bool :=
  x.any (fun z => decide (z ∉ y)) || y.any (fun z => decide (z ∉ x))

def Sensitive (p : Trial) : Prop :=
  ∃ a b, p.legal a ∧ p.legal b ∧ a.reading = b.reading ∧
    differences (values a) (values b) = 1 ∧
    (∃ z, (p.model.possible a z ∧ ¬ p.model.possible b z) ∨
      (p.model.possible b z ∧ ¬ p.model.possible a z))

def witnessAt (p : Trial) (i j : Nat) : Bool :=
  match p.docket.get? i, p.docket.get? j with
  | some a, some b => a.reading == b.reading && differences (values a) (values b) == 1 &&
      exclusive (p.independent a) (p.independent b)
  | _,_ => false

private theorem found {xs : List Input} {i : Nat} {a : Input} (h : xs.get? i = some a) :
    a ∈ xs := by
  induction xs generalizing i with
  | nil => cases i <;> cases h
  | cons b bs ih =>
    cases i with
    | zero => exact List.mem_cons.mpr (Or.inl (Option.some.inj h).symm)
    | succ j => exact List.mem_cons_of_mem _ (ih (i := j) h)

private theorem missing {xs ys : Outcomes} (h : xs.any (fun z => decide (z ∉ ys)) = true) :
    ∃ z, z ∈ xs ∧ z ∉ ys := by
  obtain ⟨z,m,w⟩ := List.any_eq_true.mp h
  exact ⟨z,m,by simpa using w⟩

theorem change (p : Trial) (ch : p.Checked) (i j : Nat)
    (h : p.witnessAt i j = true) : p.Sensitive := by
  unfold witnessAt at h
  split at h
  · rename_i a b ha hb
    have ma := found ha
    have mb := found hb
    obtain ⟨ka,_,ea,_⟩ := p.results ch a ma
    obtain ⟨kb,_,eb,_⟩ := p.results ch b mb
    simp only [Bool.and_eq_true,beq_iff_eq,exclusive,Bool.or_eq_true,← ea,← eb] at h
    refine ⟨a,b,⟨ka,ma⟩,⟨kb,mb⟩,h.1.1,h.1.2,?_⟩
    rcases h.2 with x|x
    · obtain ⟨z,u,v⟩ := missing x
      exact ⟨z,Or.inl ⟨u,v⟩⟩
    · obtain ⟨z,u,v⟩ := missing x
      exact ⟨z,Or.inr ⟨u,v⟩⟩
  · contradiction

/-- Конкретная строка опыта и распечатка другого запуска на этой строке.
Проверка расхождения делается в ядре. Получение распечатки из программы
с одной заменой проверяется отдельным воспроизводимым запуском. -/
structure Variant where
  index : Nat
  rows : Outcomes

def Disagrees (p : Trial) (v : Variant) : Prop :=
  ∃ a, p.docket.get? v.index = some a ∧ p.legal a ∧
    v.rows ≠ [] ∧ (∀ z ∈ v.rows, z.length = p.width) ∧
    ∃ z, (z ∈ v.rows ∧ ¬ p.model.possible a z) ∨ (z ∉ v.rows ∧ p.model.possible a z)

def compareVariant (p : Trial) (v : Variant) : Bool :=
  match p.docket.get? v.index with
  | none => false
  | some a => !v.rows.isEmpty && v.rows.all (fun z => z.length == p.width) &&
      exclusive v.rows (p.independent a)

theorem reject (p : Trial) (ch : p.Checked) (v : Variant)
    (h : p.compareVariant v = true) : p.Disagrees v := by
  unfold compareVariant at h
  split at h
  · contradiction
  · rename_i a eq
    have mem := found eq
    obtain ⟨key,_,same,_⟩ := p.results ch a mem
    simp only [Bool.and_eq_true,Bool.not_eq_true,List.all_eq_true,beq_iff_eq,exclusive,
      Bool.or_eq_true,← same] at h
    refine ⟨a,eq,⟨key,mem⟩,?_,h.1.2,?_⟩
    · intro empty
      have nonempty := h.1.1
      rw [empty] at nonempty
      contradiction
    rcases h.2 with bad|lost
    · obtain ⟨z,hz,miss⟩ := missing bad
      exact ⟨z,Or.inl ⟨hz,miss⟩⟩
    · obtain ⟨z,hz,miss⟩ := missing lost
      exact ⟨z,Or.inr ⟨miss,hz⟩⟩
end Trial

structure Certificate where
  position : String
  trial : Trial
  verified : trial.Verified
  sensitivity : trial.Sensitive
  intervention : Trial.Variant
  ruleChange : Trial.Variant
  rejectFirst : trial.Disagrees intervention
  rejectSecond : trial.Disagrees ruleChange

end Obligations.Audit.Trial272
