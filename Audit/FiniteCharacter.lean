import Audit.ParagraphFields
import Audit.ParagraphSources

namespace Obligations.Audit.FiniteCharacter
open Consistency ParagraphFields

/- Для семейств произвольной мощности используем максимальное расширение.
Доказательство не требует перечисления всех требований или всех исходов. -/
private abbrev Sub (x y : X → Prop) := ∀ i, x i → y i
private def union (C : (X → Prop) → Prop) : X → Prop := fun i => ∃ x, C x ∧ x i
private def chain (C : (X → Prop) → Prop) :=
  ∀ x, C x → ∀ y, C y → Sub x y ∨ Sub y x

private theorem anti {x y : X → Prop} (l : Sub x y) (r : Sub y x) : x = y :=
  funext fun i => propext ⟨l i,r i⟩

private theorem trans {x y z : X → Prop} (l : Sub x y) (r : Sub y z) : Sub x z :=
  fun i h => r i (l i h)

section Maximal
variable {X : Type u} (step : (X → Prop) → X → Prop)

private inductive Tower : (X → Prop) → Prop where
  | next {x} : Tower x → Tower (step x)
  | limit (C : (X → Prop) → Prop) : (∀ x, C x → Tower x) → chain C → Tower (union C)

private def closedBelow (x : X → Prop) :=
  ∀ y, Tower step y → Sub y x → y = x ∨ Sub (step y) x

private theorem separate (inc : ∀ x, Sub x (step x)) (x : X → Prop)
    (ok : closedBelow step x) (y) (hy : Tower step y) : Sub y x ∨ Sub (step x) y := by
  induction hy with
  | @next z hz ih =>
    rcases ih with l | r
    · rcases ok z hz l with eq | small
      · subst z; exact .inr (fun _ h => h)
      · exact .inl small
    · exact .inr (trans r (inc z))
  | limit C _ _ ih =>
    by_cases small : ∀ z, C z → Sub z x
    · left
      rintro i ⟨z,hz,h⟩
      exact small z hz i h
    · right
      apply Classical.byContradiction
      intro bad
      exact small fun z hz => (ih z hz).resolve_right (fun l => bad fun i h => ⟨z,hz,l i h⟩)

private theorem closed (inc : ∀ x, Sub x (step x)) (x) (hx : Tower step x) :
    closedBelow step x := by
  induction hx with
  | @next z _ ih =>
    intro y hy sub
    rcases separate step inc z ih y hy with small | big
    · right
      rcases ih y hy small with eq | l
      · subst y; exact fun _ h => h
      · exact trans l (inc z)
    · exact .inl (anti sub big)
  | limit C _ _ ih =>
    intro y hy sub
    by_cases all : ∀ z, C z → Sub z y
    · left
      apply anti sub
      rintro i ⟨z,hz,h⟩
      exact all z hz i h
    · right
      apply Classical.byContradiction
      intro bad
      apply all
      intro z hz
      rcases separate step inc z (ih z hz) y hy with small | big
      · rcases ih z hz y hy small with eq | l
        · subst z; exact fun _ h => h
        · exact False.elim (bad fun i h => ⟨z,hz,l i h⟩)
      · exact trans (inc z) big

private theorem fixed (inc : ∀ x, Sub x (step x)) :
    Tower step (union (Tower step)) ∧ Sub (step (union (Tower step))) (union (Tower step)) := by
  have line : chain (Tower step) := by
    intro x hx y hy
    rcases separate step inc x (closed step inc x hx) y hy with l | r
    · exact .inr l
    · exact .inl (trans (inc x) r)
  have last := Tower.limit (step := step) (Tower step) (fun _ h => h) line
  exact ⟨last,fun _ h => ⟨_,.next last,h⟩⟩

end Maximal

section Extension
variable {I O : Type} (P : I → O → Prop)

def finiteCases := ∀ ids : List I, ∃ o, ∀ i ∈ ids, P i o

private def viable (s : (O → Prop) → Prop) :=
  ∀ (ps : List (O → Prop)), (∀ p ∈ ps, s p) →
    ∀ ids : List I, ∃ o, (∀ p ∈ ps, p o) ∧ ∀ i ∈ ids, P i o

private theorem contained {X : Type u} {C : (X → Prop) → Prop} (line : chain C)
    (xs : List X) (all : ∀ i ∈ xs, union C i) :
    xs = [] ∨ ∃ s, C s ∧ ∀ i ∈ xs, s i := by
  induction xs with
  | nil => exact .inl rfl
  | cons i xs ih =>
    obtain ⟨s,hs,hi⟩ := all i (.head _)
    right
    rcases ih (fun j hj => all j (.tail _ hj)) with rfl | ⟨t,ht,tail⟩
    · exact ⟨s,hs,by simpa [List.mem_cons]⟩
    · rcases line s hs t ht with l | r
      · exact ⟨t,ht,by simp [List.mem_cons,l i hi]; exact tail⟩
      · exact ⟨s,hs,by simp [List.mem_cons,hi]; exact fun j hj => r j (tail j hj)⟩

/-- A family with the finite character property has an inclusion-maximal member. -/
theorem maximalFamily {X : Type u} (good : (X → Prop) → Prop)
    (empty : good (fun _ => False))
    (localToGlobal : ∀ s, (∀ xs : List X, (∀ i ∈ xs, s i) →
      ∃ t, good t ∧ ∀ i ∈ xs, t i) → good s) :
    ∃ s, good s ∧ ∀ t, (∀ i, s i → t i) → good t → ∀ i, t i → s i := by
  letI := Classical.propDecidable
  let can := fun s => ∃ t, Sub s t ∧ good t ∧ ¬ Sub t s
  let step := fun s => if h : can s then h.choose else s
  have inc (s) : Sub s (step s) := by
    dsimp only [step]
    split
    · rename_i h; exact h.choose_spec.1
    · exact fun _ h => h
  have valid (s) (hs : Tower step s) : good s := by
    induction hs with
    | @next t _ ih =>
      dsimp only [step]
      split
      · rename_i h; exact h.choose_spec.2.1
      · exact ih
    | limit C _ line ih =>
      apply localToGlobal
      intro xs all
      rcases contained line xs all with rfl | ⟨t,ht,ok⟩
      · exact ⟨_,empty,by simp⟩
      · exact ⟨t,ih t ht,ok⟩
  let s := union (Tower step)
  obtain ⟨last,bound⟩ := fixed step inc
  refine ⟨s,valid _ last,?_⟩
  intro t sub ok
  apply Classical.byContradiction
  intro bad
  have h : can s := ⟨t,sub,ok,bad⟩
  change Sub (step s) s at bound
  rw [show step s = h.choose from dif_pos h] at bound
  exact h.choose_spec.2.2 bound

private theorem maximal (finite : finiteCases P) :
    ∃ s, viable P s ∧ ∀ t, Sub s t → viable P t → Sub t s := by
  apply maximalFamily (viable P)
  · intro ps all ids
    obtain ⟨o,w⟩ := finite ids
    exact ⟨o,fun p m => (all p m).elim,w⟩
  intro s liftFinite ps all ids
  obtain ⟨t,ok,sub⟩ := liftFinite ps all
  exact ok ps sub ids

private def add (s : (O → Prop) → Prop) (q : O → Prop) := fun p => s p ∨ p = q

private theorem excluded {s : (O → Prop) → Prop} (q : O → Prop) (bad : ¬ viable P (add s q)) :
    ∃ (ps : List (O → Prop)) (ids : List I), (∀ p ∈ ps, s p) ∧
      ∀ o, (∀ p ∈ ps, p o) → (∀ i ∈ ids, P i o) → ¬ q o := by
  letI := Classical.propDecidable
  apply Classical.byContradiction
  intro no
  apply bad
  intro ps all ids
  let keep := ps.filter fun p => decide (s p)
  have ok : ∀ p ∈ keep, s p := fun p h => of_decide_eq_true (List.mem_filter.mp h).2
  apply Classical.byContradiction
  intro fail
  apply no
  refine ⟨keep,ids,ok,?_⟩
  intro o holds laws hq
  apply fail
  refine ⟨o,?_,laws⟩
  intro p hp
  rcases all p hp with h | rfl
  · exact holds p (List.mem_filter.mpr ⟨hp,decide_eq_true h⟩)
  · exact hq

private theorem allAppend (l r : List X) (p : X → Prop) (hl : ∀ x ∈ l, p x) (hr : ∀ x ∈ r, p x) :
    ∀ x ∈ l ++ r, p x := by
  induction l with
  | nil => exact hr
  | cons h t ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | m
    · exact hl _ (.head _)
    · exact ih (fun y hy => hl y (.tail _ hy)) x m

private theorem exclude_all {s : (O → Prop) → Prop} (qs : List X) (q : X → O → Prop)
    (bad : ∀ x ∈ qs, ¬ viable P (add s (q x))) :
    ∃ (ps : List (O → Prop)) (ids : List I), (∀ p ∈ ps, s p) ∧
      ∀ o, (∀ p ∈ ps, p o) → (∀ i ∈ ids, P i o) → ∀ x ∈ qs, ¬ q x o := by
  induction qs with
  | nil => exact ⟨[],[],by simp,by simp⟩
  | cons h t ih =>
    obtain ⟨a,b,ha,one⟩ := excluded P (q h) (bad _ (.head _))
    obtain ⟨c,d,hc,rest⟩ := ih (fun x hx => bad x (.tail _ hx))
    refine ⟨a ++ c,b ++ d,allAppend a c s ha hc,?_⟩
    intro o ps ids x hx
    rcases List.mem_cons.mp hx with rfl | m
    · exact one o (fun p hp => ps p (List.mem_append_of_mem_left _ hp))
        (fun i hi => ids i (List.mem_append_of_mem_left _ hi))
    · exact rest o (fun p hp => ps p (List.mem_append_of_mem_right _ hp))
        (fun i hi => ids i (List.mem_append_of_mem_right _ hi)) x m

private theorem pick {s : (O → Prop) → Prop} (ok : viable P s)
    (max : ∀ t, Sub s t → viable P t → Sub t s)
    (i : I) (xs : List X) (q : X → O → Prop)
    (cover : ∀ o, P i o → ∃ x ∈ xs, q x o) :
    ∃ x ∈ xs, s (q x) := by
  apply Classical.byContradiction
  intro bad
  have none (x) (hx : x ∈ xs) : ¬ viable P (add s (q x)) :=
    fun valid => bad ⟨x,hx,max _ (fun _ h => .inl h) valid _ (.inr rfl)⟩
  obtain ⟨ps,ids,all,deny⟩ := exclude_all P xs q none
  obtain ⟨o,holds,laws⟩ := ok ps all (i :: ids)
  obtain ⟨x,hx,h⟩ := cover o (laws i (.head _))
  exact deny o holds (fun j hj => laws j (.tail _ hj)) x hx h

end Extension

section Fields
variable {K I : Type} {V : K → Type}

/-- Одна проверка допускает конечное число вариантов заполнения полей.
Индекс проверок, число полей и типы значений могут быть бесконечными.
Отсутствующее поле не фиксируется. Неразрешённый вопрос можно записать
как отдельное значение в V. -/
structure Tests (P : Outcome K V → Prop) where
  Index : Type
  rows : Index → List (Report K V)
  exact : ∀ o, P o ↔ ∀ t, ∃ r ∈ rows t, extendsReport o r

private theorem realize {P : I → Outcome K V → Prop} (fallback : Outcome K V)
    {s : (Outcome K V → Prop) → Prop} (ok : viable P s) :
    ∃ o, ∀ r : Report K V, s (fun x => extendsReport x r) → extendsReport o r := by
  letI := Classical.propDecidable
  let forced := fun k (v : V k) => ∃ r : Report K V, s (fun x => extendsReport x r) ∧ r k = some v
  let o : Outcome K V := fun k => if h : ∃ v, forced k v then h.choose else fallback k
  refine ⟨o,?_⟩
  intro r hr k v hv
  have h : ∃ v, forced k v := ⟨v,r,hr,hv⟩
  obtain ⟨t,ht,eq⟩ := h.choose_spec
  obtain ⟨x,rows,_⟩ := ok [fun x => extendsReport x r,fun x => extendsReport x t]
    (by simp [List.mem_cons,hr,ht]) []
  have first : extendsReport x r := rows _ (.head _)
  have second : extendsReport x t := rows _ (.tail _ (.head _))
  simp only [o,dif_pos h]
  exact (second k _ eq).symm.trans (first k _ hv)

/-- Если любое конечное подсемейство совместимо, можно одновременно
удовлетворить все ограничения. Условие полноты вариантов двустороннее. -/
theorem compact (P : I → Outcome K V → Prop) (tests : ∀ i, Tests (P i)) :
    (∃ o, ∀ i, P i o) ↔ finiteCases P := by
  constructor
  · rintro ⟨o,h⟩ ids
    exact ⟨o,fun i _ => h i⟩
  · intro finite
    obtain ⟨fallback,_⟩ := finite []
    obtain ⟨s,ok,max⟩ := maximal P finite
    obtain ⟨o,all⟩ := realize fallback ok
    refine ⟨o,fun i => ((tests i).exact o).mpr ?_⟩
    intro t
    obtain ⟨r,mem,held⟩ := pick P ok max i ((tests i).rows t) (fun r x => extendsReport x r)
      (fun x h => ((tests i).exact x).mp h t)
    exact ⟨r,mem,all r held⟩

def single (P : Outcome K V → Prop) (rs : List (Report K V))
    (eq : ∀ o, P o ↔ ∃ r ∈ rs, extendsReport o r) : Tests P :=
  ⟨Unit,fun _ => rs,fun o => (eq o).trans ⟨fun h _ => h,fun h => h ()⟩⟩

def free : Tests (fun _ : Outcome K V => True) :=
  ⟨Empty,fun _ => [],fun _ => ⟨fun _ i => Empty.elim i,fun _ => trivial⟩⟩

variable {H R : Type} (apps : ParagraphSources.Applications I H R (Outcome K V))
  (domain : Assessment H R → Prop) (possible : Assessment H R → Outcome K V → Prop)

def application (a : Assessment H R) (i : I) (o : Outcome K V) :=
  (apps.part i).applies a →
    Composition.Witness (apps.part i).localModel ((apps.part i).inputs a) ((apps.part i).outcome o)

/-- Во всех конечных проверках сохраняются та же история, та же трактовка
и все общие ограничения дела. Повторные применения одного номера различимы. -/
def passes (a : Assessment H R) (ids : List I) :=
  ∃ o, possible a o ∧ ∀ i ∈ ids, application apps a i o

theorem registry_iff (a : Assessment H R)
    (globalTests : Tests (possible a)) (each : ∀ i, Tests (application apps a i)) :
    (∃ o, Composition.Witness (Family.model apps.atParagraph domain possible) a o) ↔
      ∀ ids, passes apps possible a ids := by
  let P : Option I → Outcome K V → Prop
    | none => possible a
    | some i => application apps a i
  have checks : ∀ i, Tests (P i) := by
    intro i
    cases i with
    | none => exact globalTests
    | some i => exact each i
  constructor
  · rintro ⟨o,h⟩ ids
    obtain ⟨ok,all⟩ := (Family.witness_iff ..).mp ((apps.witness_iff domain possible a o).mp h)
    exact ⟨o,ok,fun i _ => all i⟩
  · intro small
    have finite : finiteCases P := by
      intro ids
      obtain ⟨o,h,all⟩ := small (ids.bind Option.toList)
      refine ⟨o,?_⟩
      intro i hi
      cases i with
      | none => exact h
      | some i => exact all i ((Composition.member_bind ..).mpr ⟨some i,hi,.head _⟩)
    obtain ⟨o,w⟩ := (compact P checks).mpr finite
    exact ⟨o,(apps.witness_iff domain possible a o).mpr
      ((Family.witness_iff ..).mpr ⟨w none,fun i => w (some i)⟩)⟩

theorem registry_joint (globalTests : ∀ a, domain a → Tests (possible a))
    (each : ∀ a, domain a → ∀ i, Tests (application apps a i)) :
    JointlyRealizable (Family.model apps.atParagraph domain possible) ↔
      ∀ a, domain a → ∀ ids, passes apps possible a ids := by
  constructor
  · intro joint a valid
    exact (registry_iff apps domain possible a (globalTests a valid) (each a valid)).mp (joint a valid)
  · intro small a valid
    exact (registry_iff apps domain possible a (globalTests a valid) (each a valid)).mpr (small a valid)

theorem finite_conflict (a : Assessment H R)
    (globalTests : Tests (possible a)) (each : ∀ i, Tests (application apps a i)) :
    (¬ ∃ o, Composition.Witness (Family.model apps.atParagraph domain possible) a o) ↔
      ∃ ids, ¬ passes apps possible a ids := by
  rw [registry_iff apps domain possible a globalTests each]
  exact ⟨fun h => Classical.byContradiction fun no =>
    h fun ids => Classical.byContradiction fun bad => no ⟨ids,bad⟩,
    fun ⟨ids,bad⟩ all => bad (all ids)⟩

end Fields

/-- Почему нельзя просто снять условие о конечных альтернативах.
У любого конечного набора нижних границ есть общий размер выплаты,
у всех натуральных границ одновременно его нет. -/
example : finiteCases (fun n (x : Nat) => n ≤ x) ∧ ¬ ∃ x : Nat, ∀ n, n ≤ x := by
  constructor
  · intro ids
    induction ids with
    | nil => exact ⟨0,by simp⟩
    | cons h t ih =>
      obtain ⟨x,ok⟩ := ih
      refine ⟨max h x,?_⟩
      intro i mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ok i m) (Nat.le_max_right _ _)
  · rintro ⟨x,all⟩
    exact (Nat.not_succ_le_self x) (all (x+1))

end Obligations.Audit.FiniteCharacter
