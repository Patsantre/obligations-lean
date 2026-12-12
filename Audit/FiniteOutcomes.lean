import Audit.JointComposition

namespace Obligations.Consistency

/-- Если ни один исход из списка не удовлетворяет всем условиям, достаточно
не более одного нарушенного условия на исход. Условия могут относиться к
разным требованиям одного дела. -/
theorem finite_outcome_conflict {O I : Type} (outcomes : List O) (holds : O → I → Prop) :
    (¬ ∃ o ∈ outcomes, ∀ i, holds o i) ↔
      ∃ failed : List I, failed.length ≤ outcomes.length ∧
        ∀ o ∈ outcomes, ∃ i ∈ failed, ¬ holds o i := by
  constructor
  · intro no
    induction outcomes with
    | nil => exact ⟨[],Nat.le_refl _,by simp⟩
    | cons o os ih =>
      have missing : ¬ ∀ i, holds o i := fun ok => no ⟨o,.head _,ok⟩
      obtain ⟨i,hi⟩ := Classical.not_forall.mp missing
      obtain ⟨others,small,cover⟩ := ih (fun ⟨x,hx,ok⟩ => no ⟨x,.tail _ hx,ok⟩)
      refine ⟨i :: others,Nat.succ_le_succ small,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | inTail
      · exact ⟨i,.head _,hi⟩
      · obtain ⟨j,hj,bad⟩ := cover x inTail
        exact ⟨j,.tail _ hj,bad⟩
  · rintro ⟨failed,_,cover⟩ ⟨o,member,all⟩
    obtain ⟨i,_,bad⟩ := cover o member
    exact bad (all i)

/-- Для полного конечного списка допустимых исходов проверка всех наборов
выводов указанного размера достаточна для всей совокупности правил на срезе. -/
theorem witness_iff_bounded_findings (m : Model H R N C F O) (a : Assessment H R)
    (outcomes : List O) (complete : ∀ o, m.possible a o ↔ o ∈ outcomes) :
    let D := { d : N × C × F // m.derives a d.1 d.2.1 d.2.2 }
    (∃ o, Composition.Witness m a o) ↔
      ∀ checks : List D, checks.length ≤ outcomes.length →
        ∃ o, m.possible a o ∧ ∀ d ∈ checks, m.satisfies o d.val.2.1 d.val.2.2 := by
  let D := { d : N × C × F // m.derives a d.1 d.2.1 d.2.2 }
  let holds (o : O) (d : D) := m.satisfies o d.val.2.1 d.val.2.2
  constructor
  · rintro ⟨o,ok,law⟩ checks _
    exact ⟨o,ok,fun d _ => law _ _ _ d.property⟩
  · intro bounded
    have existsAll : ∃ o ∈ outcomes, ∀ d, holds o d := by
      apply Classical.byContradiction
      intro no
      obtain ⟨checks,small,cover⟩ := (finite_outcome_conflict outcomes holds).mp no
      obtain ⟨o,ok,all⟩ := bounded checks small
      obtain ⟨d,mem,bad⟩ := cover o ((complete o).mp ok)
      exact bad (all d mem)
    obtain ⟨o,mem,all⟩ := existsAll
    exact ⟨o,(complete o).mpr mem,fun n c f rule => all ⟨(n,c,f),rule⟩⟩

namespace Composition

/-- Все пары локальных исходов, согласующиеся по общей части дела. -/
def joinOutcomes (xs : List X) (ys : List Y) (agrees : X → Y → Bool) : List (X × Y) :=
  xs.bind (fun x => (ys.filter (agrees x)).map (fun y => (x,y)))

theorem member_bind (f : X → List Y) (xs : List X) (y : Y) :
    y ∈ xs.bind f ↔ ∃ x ∈ xs, y ∈ f x := by
  have append (a b : List Y) : y ∈ a ++ b ↔ y ∈ a ∨ y ∈ b := by
    induction a with
    | nil => simp
    | cons h t ih => simp [List.cons_append,List.mem_cons,ih,or_assoc]
  induction xs with
  | nil => simp [List.bind]
  | cons h t ih =>
    change y ∈ f h ++ t.bind f ↔ _
    rw [append]
    constructor
    · rintro (head | rest)
      · exact ⟨h,.head _,head⟩
      · obtain ⟨x,hx,mem⟩ := ih.mp rest
        exact ⟨x,.tail _ hx,mem⟩
    · rintro ⟨x,hx,mem⟩
      rcases List.mem_cons.mp hx with rfl | tail
      · exact Or.inl mem
      · exact Or.inr (ih.mpr ⟨x,tail,mem⟩)

theorem mem_joinOutcomes (xs : List X) (ys : List Y) (agrees : X → Y → Bool) (x : X) (y : Y) :
    (x,y) ∈ joinOutcomes xs ys agrees ↔ x ∈ xs ∧ y ∈ ys ∧ agrees x y = true := by
  constructor
  · intro h
    obtain ⟨a,ha,rest⟩ := (member_bind ..).mp h
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp rest
    cases eq
    exact ⟨ha,List.mem_filter.mp hb⟩
  · rintro ⟨hx,hy,ok⟩
    exact (member_bind ..).mpr ⟨x,hx,List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨hy,ok⟩,rfl⟩⟩

/-- Полные списки локальных свидетелей дают полный список свидетелей общей
модели при точной исполняемой проверке согласования. -/
theorem witness_iff_mem_join (l : Model HL RL NL CL FL X) (r : Model HR RR NR CR FR Y)
    (left : Projection H R HL RL) (right : Projection H R HR RR)
    (agree : Assessment H R → X → Y → Prop) (a : Assessment H R)
    (xs : List X) (ys : List Y) (test : X → Y → Bool)
    (lx : ∀ x, Witness l (left a) x ↔ x ∈ xs)
    (ry : ∀ y, Witness r (right a) y ↔ y ∈ ys)
    (correct : ∀ x ∈ xs, ∀ y ∈ ys, test x y = true ↔ agree a x y) (o : X × Y) :
    Witness (model l r left right agree) a o ↔ o ∈ joinOutcomes xs ys test := by
  obtain ⟨x,y⟩ := o
  rw [witness_iff,mem_joinOutcomes,lx,ry]
  exact ⟨fun ⟨hx,hy,h⟩ => ⟨hx,hy,(correct _ hx _ hy).mpr h⟩,
    fun ⟨hx,hy,h⟩ => ⟨hx,hy,(correct _ hx _ hy).mp h⟩⟩

end Composition

end Obligations.Consistency
