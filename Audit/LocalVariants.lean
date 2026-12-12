import Audit.Determined

namespace Obligations.Audit.LocalVariants
open Consistency Paragraphs

/-- Только гл. 6 §§ 4 и 8. Результат зачёта содержит служебное время
записи, а правило о согласии при новации охватывает обеспечения третьих лиц. -/
def restricted : Paragraph → Bool
  | ⟨.termination,⟨3,_⟩⟩ | ⟨.termination,⟨7,_⟩⟩ => true
  | _ => false

/-- Для каждого требования, по которому выведено хотя бы одно заключение,
сравниваются ответы на ВСЕ возможные заключения, в том числе невыведенные. -/
def replies (m : Model H R N C F O) (a : Assessment H R) (x y : O) :=
  ∀ n c f, m.derives a n c f → ∀ g, m.satisfies x c g ↔ m.satisfies y c g

def same (p : Paragraph) (m : Model H R N C F O) (a : Assessment H R) (x y : O) :=
  if restricted p then replies m a x y else x = y

def Bounded (p : Paragraph) := ∀ args, let m := (instanceAt p args).model
  ∀ a, m.admissible a → ∃ xs : List (instanceAt p args).Outcome,
    ∀ x, Composition.Witness m a x → ∃ y ∈ xs, same p m a x y ∧ Composition.Witness m a y

private theorem determined (p : Paragraph) (h : Determined.Exact p) : Bounded p := by
  intro args m a valid
  obtain ⟨x,w⟩ := (instanceAt p args).registered.realizable (entry p).proved a valid
  refine ⟨[x],fun y v => ⟨x,.head _,?_,w⟩⟩
  have eq := h args a valid y x v w
  subst y
  unfold same
  split
  · exact fun _ _ _ _ _ => Iff.rfl
  · rfl

private def upto : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: upto n

private theorem contains (n b : Nat) (h : n ≤ b) : n ∈ upto b := by
  induction b with
  | zero => simp [upto,List.mem_cons,show n = 0 by omega]
  | succ b ih =>
    by_cases eq : n = b+1
    · subst n; exact .head _
    · exact .tail _ (ih (by omega))

/-- Внешняя оценка вариантов до проверки их допустимости. -/
def candidates : (p : Paragraph) → (args : (entry p).schema.Parameters) →
    Assessment (instanceAt p args).History (instanceAt p args).Reading →
    List (instanceAt p args).Outcome
  | ⟨.security,⟨4,_⟩⟩, _, a => none :: (upto a.history.accrued.amount).map some
  | ⟨.security,⟨11,_⟩⟩, _, a => upto a.history.collectible
  | ⟨.security,⟨19,_⟩⟩, _, a =>
    let b := a.history.pockets
    (upto b.bank).bind fun i => (upto b.principal).bind fun j =>
      (upto b.surety).map fun k => ⟨i,j,k⟩
  | ⟨.security,⟨21,_⟩⟩, _, a =>
    let h := a.history
    let full := max h.interest h.sameDelayLoss + h.otherLoss
    let result := fun n => (n,n-h.credited)
    [result (min full (h.available.getD full)),result full]
  | _, _, _ => []

def Enumerated (p : Paragraph) := ∀ args a x,
  Composition.Witness (instanceAt p args).model a x → x ∈ candidates p args a

private theorem enumerated_bound (p : Paragraph) (h : Enumerated p) : Bounded p := by
  intro args m a _
  refine ⟨candidates p args a, fun x w => ⟨x,h args a x w,?_,w⟩⟩
  unfold same
  split
  · exact fun _ _ _ _ _ => Iff.rfl
  · rfl

private theorem reduction : Enumerated ⟨.security,4⟩ := by
  intro _ a x w
  cases x with
  | none => exact .head _
  | some n => exact .tail _ (List.mem_map.mpr ⟨n,contains _ _ w.1.2.2.1,rfl⟩)

private theorem filing : Enumerated ⟨.security,11⟩ := by
  intro _ a x w
  exact contains _ _ (Nat.le_trans w.1.2 (Nat.min_le_left _ _))

private theorem damages : Enumerated ⟨.security,19⟩ := by
  intro _ a x w
  obtain ⟨_,i,j,k⟩ := w.1.1
  refine (Composition.member_bind ..).mpr ⟨_,contains _ _ i,?_⟩
  exact (Composition.member_bind ..).mpr ⟨_,contains _ _ j,List.mem_map.mpr ⟨_,contains _ _ k,rfl⟩⟩

private theorem liability : Enumerated ⟨.security,21⟩ := by
  intro _ a
  let h := a.history
  let full := max h.interest h.sameDelayLoss + h.otherLoss
  let capped := min full (h.available.getD full)
  rintro ⟨n,k⟩ w
  have choices : n = capped ∨ n = full := by
    have allowed := w.1.1
    change (match h.conduct with
      | .absenceOfIntentProved => n = capped
      | .intentional | .absenceNotProvedInCourt => n = full
      | .unresolved => n = capped ∨ n = full) at allowed
    cases hc : h.conduct <;> rw [hc] at allowed <;>
      first | exact allowed | exact .inl allowed | exact .inr allowed
  have eq : k = n - h.credited := w.1.2
  subst k
  rcases choices with rfl | rfl
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)

private theorem posting : Bounded ⟨.termination,3⟩ := by
  rintro ⟨P,eq,_⟩ m a valid
  obtain ⟨y,w⟩ := SetoffPostingConsistency.posting_realizable a valid
  refine ⟨[y],fun x v => ⟨y,.head _,?_,w⟩⟩
  intro n c f d g
  have h : 2 * x.applied c = 2 * y.applied c := (v.2 n c f d).symm.trans (w.2 n c f d)
  change g = 2 * x.applied c ↔ g = 2 * y.applied c
  rw [h]

private theorem novation : Bounded ⟨.termination,7⟩ := by
  rintro ⟨P,eq,_⟩ m a valid
  obtain ⟨y,w⟩ := NovationConsentConsistency.consent_realizable a valid
  refine ⟨[y],fun x v => ⟨y,.head _,?_,w⟩⟩
  intro n c f d g
  have h : x c = y c := (v.2 n c f d).symm.trans (w.2 n c f d)
  change g = x c ↔ g = y c
  rw [h]

private def enumeration : (p : Paragraph) → Option (PLift (Enumerated p))
  | ⟨.security,⟨4,_⟩⟩ => some ⟨reduction⟩
  | ⟨.security,⟨11,_⟩⟩ => some ⟨filing⟩
  | ⟨.security,⟨19,_⟩⟩ => some ⟨damages⟩
  | ⟨.security,⟨21,_⟩⟩ => some ⟨liability⟩
  | _ => none

private def extra (p : Paragraph) : Option (PLift (Bounded p)) :=
  match enumeration p with
  | some h => some ⟨enumerated_bound p h.down⟩
  | none => match p with
    | ⟨.termination,⟨3,_⟩⟩ => some ⟨posting⟩
    | ⟨.termination,⟨7,_⟩⟩ => some ⟨novation⟩
    | _ => none

private def certificate (p : Paragraph) : Option (PLift (Bounded p)) :=
  match Determined.proof p with
  | some h => some ⟨determined p h.down⟩
  | none => extra p

theorem complete : ParagraphReview.paragraphs.all (fun p => (certificate p).isSome) = true := rfl
example : (ParagraphReview.paragraphs.filter (fun p => !restricted p)).length = 103 := rfl

theorem bounded (p : Paragraph) : Bounded p := by
  have yes := List.all_eq_true.mp complete p (ParagraphReview.covers p)
  cases h : certificate p with
  | none => simp [h] at yes
  | some c => exact c.down

theorem finite_witnesses (p : Paragraph) (args : (entry p).schema.Parameters) (a)
    (valid : (instanceAt p args).model.admissible a) :
    let m := (instanceAt p args).model
    ∃ xs : List (instanceAt p args).Outcome,
      (∀ y ∈ xs, Composition.Witness m a y) ∧
      ∀ x, Composition.Witness m a x → ∃ y ∈ xs, same p m a x y := by
  letI := Classical.propDecidable
  intro m
  obtain ⟨xs,cover⟩ := bounded p args a valid
  refine ⟨xs.filter (fun y => decide (Composition.Witness m a y)),?_,?_⟩
  · exact fun y mem => of_decide_eq_true (List.mem_filter.mp mem).2
  · intro x w
    obtain ⟨y,mem,h,v⟩ := cover x w
    exact ⟨y,List.mem_filter.mpr ⟨mem,decide_eq_true v⟩,h⟩

theorem full_finite (p : Paragraph) (full : restricted p = false)
    (args : (entry p).schema.Parameters) (a) (valid : (instanceAt p args).model.admissible a) :
    ∃ xs : List (instanceAt p args).Outcome,
      ∀ x, Composition.Witness (instanceAt p args).model a x ↔ x ∈ xs := by
  obtain ⟨xs,sound,cover⟩ := finite_witnesses p args a valid
  refine ⟨xs,fun x => ⟨fun w => ?_,sound x⟩⟩
  obtain ⟨y,mem,h⟩ := cover x w
  simp [same,full] at h
  exact h.symm ▸ mem

/-- В модели проводок момент результата не ограничен даже при фиксированной дате дела. -/
theorem posting_unbounded {P : Type} [DecidableEq P] (a)
    (valid : (SetoffPostingConsistency.model P).admissible a) (b : Nat) :
    ∃ r, Composition.Witness (SetoffPostingConsistency.model P) a r ∧ b < r.asOf.day := by
  obtain ⟨r,w⟩ := SetoffPostingConsistency.posting_realizable a valid
  exact ⟨{r with asOf := ⟨b+1,0⟩},⟨w.1,w.2⟩,Nat.lt_succ_self _⟩

open ParagraphFields

structure Use (H R K : Type) (V : K → Type) where
  number : Paragraph
  args : (entry number).schema.Parameters
  applies : Assessment H R → Prop
  inputs : Assessment H R → Assessment (instanceAt number args).History (instanceAt number args).Reading
  encode : (instanceAt number args).Outcome → Report K V

variable {H R K I : Type} {V : K → Type} (u : Use H R K V) (a : Assessment H R)

def accepts (o : Outcome K V) :=
  u.applies a → ∃ x, Composition.Witness (instanceAt u.number u.args).model (u.inputs a) x ∧
    extendsReport o (u.encode x)

def validUse := u.applies a →
  let m := (instanceAt u.number u.args).model
  m.admissible (u.inputs a) ∧ ∀ x y, Composition.Witness m (u.inputs a) x →
    Composition.Witness m (u.inputs a) y → same u.number m (u.inputs a) x y → u.encode x = u.encode y

noncomputable def tests (ok : validUse u a) : FiniteCharacter.Tests (accepts u a) := by
  letI := Classical.propDecidable
  if active : u.applies a then
    have cs := finite_witnesses u.number u.args (u.inputs a) (ok active).1
    refine FiniteCharacter.single _ (cs.choose.map u.encode) ?_
    intro o
    obtain ⟨sound,cover⟩ := cs.choose_spec
    constructor
    · intro h
      obtain ⟨x,w,ext⟩ := h active
      obtain ⟨y,mem,s⟩ := cover x w
      rw [(ok active).2 x y w (sound y mem) s] at ext
      exact ⟨_,List.mem_map.mpr ⟨y,mem,rfl⟩,ext⟩
    · rintro ⟨r,mem,ext⟩ _
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
      exact ⟨y,sound y hy,ext⟩
  else
    exact ⟨Empty,fun _ => [],fun _ => ⟨fun _ i => Empty.elim i,fun _ h => False.elim (active h)⟩⟩

theorem archive_iff (uses : I → Use H R K V) (ok : ∀ i, validUse (uses i) a) :
    (∃ o, ∀ i, accepts (uses i) a o) ↔ FiniteCharacter.finiteCases (fun i => accepts (uses i) a) :=
  FiniteCharacter.compact _ (fun i => tests (uses i) a (ok i))

def fixed (p : Paragraph) := (Determined.proof p).isSome || restricted p
example : (ParagraphReview.paragraphs.filter fixed).length = 101 := rfl

private theorem classified : ParagraphReview.paragraphs.all
    (fun p => fixed p || (enumeration p).isSome) = true := rfl

theorem variable_cases (p : Paragraph) (h : fixed p ≠ true) : Enumerated p := by
  have yes := List.all_eq_true.mp classified p (ParagraphReview.covers p)
  cases e : enumeration p with
  | none => simp [h,e] at yes
  | some c => exact c.down

theorem fixed_same (p : Paragraph) (h : fixed p = true)
    (args : (entry p).schema.Parameters) (b) (x y)
    (valid : (instanceAt p args).model.admissible b)
    (v : Composition.Witness (instanceAt p args).model b x)
    (w : Composition.Witness (instanceAt p args).model b y) :
    same p (instanceAt p args).model b x y := by
  by_cases r : restricted p = true
  · have casesP : p = ⟨.termination,3⟩ ∨ p = ⟨.termination,7⟩ := by
      unfold restricted at r
      split at r
      · exact .inl rfl
      · exact .inr rfl
      · contradiction
    rcases casesP with rfl | rfl <;> rcases args with ⟨P,eq,_⟩
    · intro n c f d g
      have e : 2 * x.applied c = 2 * y.applied c := (v.2 n c f d).symm.trans (w.2 n c f d)
      change g = 2 * x.applied c ↔ g = 2 * y.applied c
      rw [e]
    · intro n c f d g
      have e : x c = y c := (v.2 n c f d).symm.trans (w.2 n c f d)
      change g = x c ↔ g = y c
      rw [e]
  · have mem : p ∈ Determined.covered :=
      List.mem_filter.mpr ⟨ParagraphReview.covers p,by simpa [fixed,r] using h⟩
    simpa [same,r] using Determined.covered_exact p mem args b valid x y v w

/-- Для 101 номера достаточно проверять пары при произвольном числе применений.
Свободные поля заполняются из fallback. Дополнительных ограничений на них здесь нет. -/
theorem pairs_iff (uses : I → Use H R K V) (ok : ∀ i, validUse (uses i) a)
    (unique : ∀ i, (uses i).applies a → fixed (uses i).number = true)
    (fallback : Outcome K V) :
    (∃ o, ∀ i, accepts (uses i) a o) ↔
      ∀ i j, ∃ o, accepts (uses i) a o ∧ accepts (uses j) a o := by
  constructor
  · rintro ⟨o,all⟩ i j
    exact ⟨o,all i,all j⟩
  intro pairs
  let demands := fun k (v : V k) => ∃ i, ∀ o, accepts (uses i) a o → o k = v
  have fill : ∀ k, ∃ z, ∀ v, demands k v → z = v := by
    intro k
    by_cases h : ∃ v, demands k v
    · obtain ⟨v,i,hi⟩ := h
      refine ⟨v,?_⟩
      rintro w ⟨j,hj⟩
      obtain ⟨o,l,r⟩ := pairs i j
      exact (hi o l).symm.trans (hj o r)
    · exact ⟨fallback k,fun v d => False.elim (h ⟨v,d⟩)⟩
  refine ⟨fun k => (fill k).choose,?_⟩
  intro i active
  obtain ⟨_,l,_⟩ := pairs i i
  obtain ⟨x,w,_⟩ := l active
  refine ⟨x,w,?_⟩
  intro k v h
  apply (fill k).choose_spec v
  refine ⟨i,?_⟩
  intro o acc
  obtain ⟨y,q,ext⟩ := acc active
  obtain ⟨valid,eq⟩ := ok i active
  rw [eq x y w q (fixed_same _ (unique i active) _ _ _ _ valid w q)] at h
  exact ext k v h

end Obligations.Audit.LocalVariants
