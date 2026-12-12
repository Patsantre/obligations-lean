import Audit.ParagraphReview

namespace Obligations.Audit.ParagraphSources
open Consistency Paragraphs

/-- Первая запись реестра, использующая ту же локальную теорему. -/
private def aliasOf : Paragraph → Option Paragraph
  | ⟨.notion,⟨2,_⟩⟩ => some ⟨.notion,0⟩
  | ⟨.performance,⟨4,_⟩⟩ => some ⟨.notion,1⟩
  | ⟨.performance,⟨15,_⟩⟩ => some ⟨.notion,3⟩
  | ⟨.performance,⟨16,_⟩⟩ => some ⟨.notion,4⟩
  | ⟨.performance,⟨13,_⟩⟩ => some ⟨.performance,2⟩
  | ⟨.performance,⟨19,_⟩⟩ | ⟨.performance,⟨20,_⟩⟩ => some ⟨.performance,18⟩
  | ⟨.security,⟨2,_⟩⟩ | ⟨.security,⟨3,_⟩⟩ => some ⟨.security,1⟩
  | ⟨.security,⟨6,_⟩⟩ | ⟨.security,⟨7,_⟩⟩ | ⟨.security,⟨8,_⟩⟩ => some ⟨.security,5⟩
  | ⟨.security,⟨13,_⟩⟩ => some ⟨.security,12⟩
  | ⟨.security,⟨18,_⟩⟩ => some ⟨.security,17⟩
  | ⟨.security,⟨25,_⟩⟩ => some ⟨.security,24⟩
  | ⟨.security,⟨27,_⟩⟩ => some ⟨.security,26⟩
  | ⟨.succession,⟨1,_⟩⟩ | ⟨.succession,⟨2,_⟩⟩ => some ⟨.succession,0⟩
  | ⟨.liability,⟨11,_⟩⟩ => some ⟨.liability,10⟩
  | ⟨.liability,⟨14,_⟩⟩ => some ⟨.liability,13⟩
  | ⟨.termination,⟨2,_⟩⟩ => some ⟨.termination,0⟩
  | ⟨.termination,⟨10,_⟩⟩ => some ⟨.termination,9⟩
  | ⟨.termination,⟨12,_⟩⟩ => some ⟨.termination,11⟩
  | _ => none

def leader (p : Paragraph) := (aliasOf p).getD p

def roots := ParagraphReview.paragraphs.filter fun p => (aliasOf p).isNone

example : roots.length = 82 := rfl

set_option maxHeartbeats 1500000 in
private theorem target (p q : Paragraph) (h : aliasOf p = some q) :
    aliasOf q = none ∧ entry q = entry p := by
  unfold aliasOf at h
  split at h <;> cases h <;> exact ⟨rfl,rfl⟩

theorem same_entry (p : Paragraph) : entry (leader p) = entry p := by
  cases h : aliasOf p with
  | none => simp [leader,h]
  | some q => simpa [leader,h] using (target p q h).2

theorem registered (p : Paragraph) : (entry (leader p)).statement = (entry p).statement :=
  congrArg Certificate.statement (same_entry p)

theorem leader_root (p : Paragraph) : leader p ∈ roots := by
  apply List.mem_filter.mpr
  refine ⟨ParagraphReview.covers _,?_⟩
  cases h : aliasOf p with
  | none => simp [leader,h]
  | some q => simp [leader,h,(target p q h).1]

abbrev Root := {q : Paragraph // q ∈ roots}
def source (p : Paragraph) : Root := ⟨leader p,leader_root p⟩

/-- Применимость проверяется для каждого исходного параграфа. Проверка
общей модели нужна, если применима хотя бы одна запись её группы. -/
def grouped (parts : Root → Family.Part H R O) (active : Paragraph → Assessment H R → Prop)
    (q : Root) : Family.Part H R O :=
  {parts q with applies := fun a => (parts q).applies a ∧ ∃ p, source p = q ∧ active p a}

def expanded (parts : Root → Family.Part H R O) (active : Paragraph → Assessment H R → Prop)
    (p : Paragraph) : Family.Part H R O := {parts (source p) with applies := fun a => (parts (source p)).applies a ∧ active p a}

theorem shared_witness (parts : Root → Family.Part H R O) (active : Paragraph → Assessment H R → Prop)
    (domain : Assessment H R → Prop) (possible : Assessment H R → O → Prop) (a : Assessment H R) (o : O) :
    Composition.Witness (Family.model (expanded parts active) domain possible) a o ↔
      Composition.Witness (Family.model (grouped parts active) domain possible) a o := by
  rw [Family.witness_iff,Family.witness_iff]
  constructor
  · rintro ⟨ok,all⟩
    refine ⟨ok,?_⟩
    rintro q ⟨base,p,rfl,h⟩
    exact all p ⟨base,h⟩
  · rintro ⟨ok,all⟩
    exact ⟨ok,fun p h => all (source p) ⟨h.1,p,rfl,h.2⟩⟩

/-- У конкретного дела могут быть разные типы данных по параграфам.
Тогда перенос на 82 записи требует проверки совпадения ограничений
на каждом общем исходе для всех применимых параграфов. -/
theorem case_witness (book : Paragraph → Family.Part H R O) (parts : Root → Family.Part H R O)
    (domain : Assessment H R → Prop) (possible : Assessment H R → O → Prop) (a : Assessment H R)
    (applicable : ∀ p, (book p).applies a → (parts (source p)).applies a)
    (agree : ∀ p, (book p).applies a → ∀ o,
      Composition.Witness (book p).localModel ((book p).inputs a) ((book p).outcome o) ↔
      Composition.Witness (parts (source p)).localModel ((parts (source p)).inputs a)
        ((parts (source p)).outcome o)) (o : O) :
    Composition.Witness (Family.model book domain possible) a o ↔
      Composition.Witness (Family.model (grouped parts (fun p => (book p).applies)) domain possible) a o := by
  rw [← shared_witness,Family.witness_iff,Family.witness_iff]
  constructor
  · rintro ⟨ok,all⟩
    exact ⟨ok,fun p h => (agree p h.2 o).mp (all p h.2)⟩
  · rintro ⟨ok,all⟩
    exact ⟨ok,fun p h => (agree p h o).mpr (all p ⟨applicable p h,h⟩)⟩

theorem paragraph_gap (parts : Root → Family.Part H R O) (active : Paragraph → Assessment H R → Prop)
    (domain : Assessment H R → Prop) (possible : Assessment H R → O → Prop)
    (a : Assessment H R) (p : Paragraph) (c : (parts (source p)).Claim) :
    (Family.model (expanded parts active) domain possible).gap a ⟨p,c⟩ ↔ active p a ∧
      (Family.model (grouped parts active) domain possible).gap a ⟨source p,c⟩ := by
  constructor
  · rintro ⟨⟨base,applies⟩,gap⟩
    exact ⟨applies,⟨base,p,rfl,applies⟩,gap⟩
  · rintro ⟨applies,⟨base,_⟩,gap⟩
    exact ⟨⟨base,applies⟩,gap⟩

theorem shared_registration (parts : Root → Family.Part H R O)
    (registeredRoots : ∀ q, Specializes (parts q).localModel (entry q.val).statement) (p : Paragraph) :
    Specializes (parts (source p)).localModel (entry p).statement :=
  registered p ▸ registeredRoots (source p)

/-- Когда дело использует одни параметры и проекции внутри каждой группы,
достаточно задать их для 82 источников. Применимость остаётся у параграфа. -/
def rootParts (args : (q : Root) → (entry q.val).schema.Parameters)
    (inputs : (q : Root) → Projection H R (instanceAt q.val (args q)).History
      (instanceAt q.val (args q)).Reading)
    (out : (q : Root) → O → (instanceAt q.val (args q)).Outcome) :
    Root → Family.Part H R O :=
  fun q => bookPart q.val (args q) (inputs q) (out q) (fun _ => True)

theorem root_parts_registered (args inputs out) (active : Paragraph → Assessment H R → Prop) (p : Paragraph) :
    Specializes ((expanded (rootParts (O := O) args inputs out) active p).localModel) (entry p).statement :=
  shared_registration (rootParts args inputs out) (fun q => (instanceAt q.val (args q)).registered) p

/-- Индекс сохраняет отдельное применение параграфа. Даже при совпадении
номера у двух требований могут отличаться факты, параметры и проекции. -/
structure Applications (I H R O : Type) where
  number : I → Paragraph
  part : I → Family.Part H R O
  registered : ∀ i, Specializes (part i).localModel (entry (number i)).statement

namespace Applications

variable (apps : Applications I H R O) (domain : Assessment H R → Prop)
  (possible : Assessment H R → O → Prop)

def atParagraph (p : Paragraph) : Family.Part H R O :=
  let rows := fun i : {i // apps.number i = p} => apps.part i.val
  { Family.part (Family.model rows (fun _ => True) (fun _ _ => True)) Projection.identity id with
    applies := fun a => ∃ i, apps.number i = p ∧ (apps.part i).applies a }

theorem witness_iff (a : Assessment H R) (o : O) :
    Composition.Witness (Family.model apps.atParagraph domain possible) a o ↔
      Composition.Witness (Family.model apps.part domain possible) a o := by
  rw [Family.witness_iff,Family.witness_iff]
  constructor
  · rintro ⟨ok,all⟩
    refine ⟨ok,fun i active => ?_⟩
    have group := all (apps.number i) ⟨i,rfl,active⟩
    exact ((Family.witness_iff ..).mp group).2 ⟨i,rfl⟩ active
  · rintro ⟨ok,all⟩
    refine ⟨ok,fun p _ => ?_⟩
    exact (Family.witness_iff ..).mpr ⟨trivial,fun i h => all i.val h⟩

theorem joint_iff :
    JointlyRealizable (Family.model apps.atParagraph domain possible) ↔
      JointlyRealizable (Family.model apps.part domain possible) := by
  constructor <;> intro joint a valid <;> obtain ⟨o,w⟩ := joint a valid
  · exact ⟨o,(apps.witness_iff domain possible a o).mp w⟩
  · exact ⟨o,(apps.witness_iff domain possible a o).mpr w⟩

theorem gap_iff (a : Assessment H R) (i : I) (c : (apps.part i).Claim) :
    (Family.model apps.atParagraph domain possible).gap a ⟨apps.number i,⟨⟨i,rfl⟩,c⟩⟩ ↔
      (Family.model apps.part domain possible).gap a ⟨i,c⟩ := by
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨⟨i,rfl,h.1⟩,h⟩

theorem local_realizable (i : I) : JointlyRealizable (apps.part i).localModel :=
  (apps.registered i).realizable (entry (apps.number i)).proved

end Applications

end Obligations.Audit.ParagraphSources
