import Audit.ParagraphReview

namespace Obligations.Audit.ParagraphFields
open Consistency Paragraphs

/-- Отсутствие значения означает, что данная ведомость не фиксирует поле.
Для самого значения возможен отдельный тип, включающий юридический пробел. -/
abbrev Report (K : Type) (V : K → Type) := (k : K) → Option (V k)
abbrev Outcome (K : Type) (V : K → Type) := (k : K) → V k

variable {K : Type} {V : K → Type}
variable (report : Paragraph → Report K V)

def extendsReport (o : Outcome K V) (row : Report K V) :=
  ∀ k v, row k = some v → o k = v

def compatible :=
  ∀ p q k x y, report p k = some x → report q k = some y → x = y

private def collect (ps : List Paragraph) (other : Outcome K V) (k : K) : V k :=
  match ps with
  | [] => other k
  | p :: rest => (report p k).getD (collect rest other k)

def assemble (other : Outcome K V) : Outcome K V :=
  collect report ParagraphReview.paragraphs other

private theorem collect_preserves (ok : compatible report) (other : Outcome K V) (ps : List Paragraph) :
    ∀ p ∈ ps, extendsReport (collect report ps other) (report p) := by
  induction ps with
  | nil => simp
  | cons q qs ih =>
    intro p member k v value
    cases head : report q k with
    | some x => simpa [collect,head] using ok q p k x v head value
    | none =>
      rcases List.mem_cons.mp member with eq | tail
      · subst p; rw [head] at value; contradiction
      · simpa [collect,head] using ih p tail k v value

theorem assemble_exact (other : Outcome K V) :
    compatible report ↔ ∀ p, extendsReport (assemble report other) (report p) := by
  constructor
  · intro ok p
    exact collect_preserves report ok other _ p (ParagraphReview.covers p)
  · intro all p q k x y one two
    exact (all p k x one).symm.trans (all q k y two)

theorem assemble_existing (o : Outcome K V) (fits : ∀ p, extendsReport o (report p)) :
    assemble report o = o := by
  funext k
  unfold assemble
  induction ParagraphReview.paragraphs with
  | nil => rfl
  | cons p ps ih =>
    cases h : report p k with
    | none => simpa [collect,h] using ih
    | some v => simpa [collect,h] using (fits p k v h).symm

/-- Для фиксированных ведомостей учитываются также ограничения всего дела
и свободные поля. Любой допустимый общий исход воспроизводится сборкой. -/
theorem witness_exact (parts : Paragraph → Family.Part H R (Outcome K V))
    (domain : Assessment H R → Prop) (possible : Assessment H R → Outcome K V → Prop)
    (a : Assessment H R)
    (localProof : ∀ p, (parts p).applies a → ∀ o, extendsReport o (report p) →
      Composition.Witness (parts p).localModel ((parts p).inputs a) ((parts p).outcome o)) :
    (∃ o, Composition.Witness (Family.model parts domain possible) a o ∧
      ∀ p, extendsReport o (report p)) ↔
      compatible report ∧ ∃ other, possible a (assemble report other) := by
  constructor
  · rintro ⟨o,w,rows⟩
    have same := assemble_existing report o rows
    exact ⟨(assemble_exact report o).mpr (by rw [same]; exact rows),o,by rw [same]; exact ((Family.witness_iff ..).mp w).1⟩
  · rintro ⟨ok,other,legal⟩
    have rows := (assemble_exact report other).mp ok
    exact ⟨_,(Family.witness_iff ..).mpr ⟨legal,fun p active => localProof p active _ (rows p)⟩,rows⟩

section Diagnostic
variable [∀ k, DecidableEq (V k)]

def clash (p q : Paragraph) (k : K) : Bool :=
  match report p k,report q k with
  | some x,some y => x != y
  | _,_ => false

def conflictsAt (k : K) : List (Paragraph × Paragraph) :=
  ParagraphReview.paragraphs.bind fun p =>
    (ParagraphReview.paragraphs.filter fun q => clash report p q k).map fun q => (p,q)

theorem conflict_exact (p q : Paragraph) (k : K) :
    (p,q) ∈ conflictsAt report k ↔ ∃ x y, report p k = some x ∧ report q k = some y ∧ x ≠ y := by
  have membership : (p,q) ∈ conflictsAt report k ↔ clash report p q k = true := by
    constructor
    · intro h
      obtain ⟨_,_,m⟩ := (Composition.member_bind ..).mp h
      obtain ⟨_,found,eq⟩ := List.mem_map.mp m
      cases eq
      exact (List.mem_filter.mp found).2
    · intro h
      exact (Composition.member_bind ..).mpr ⟨p,ParagraphReview.covers p,
        List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨ParagraphReview.covers q,h⟩,rfl⟩⟩
  rw [membership]
  cases x : report p k <;> cases y : report q k <;> simp [clash,x,y]

theorem check_all_fields (keys : List K) (full : ∀ k, k ∈ keys) :
    (∀ k ∈ keys, conflictsAt report k = []) ↔ compatible report := by
  constructor
  · intro empty p q k x y hx hy
    apply Classical.byContradiction
    intro diff
    have mem := (conflict_exact report p q k).mpr ⟨x,y,hx,hy,diff⟩
    rw [empty k (full k)] at mem
    contradiction
  · intro ok k _
    cases h : conflictsAt report k with
    | nil => rfl
    | cons pair tail =>
      have mem : pair ∈ conflictsAt report k := h ▸ List.Mem.head _
      obtain ⟨p,q⟩ := pair
      obtain ⟨x,y,hx,hy,bad⟩ := (conflict_exact report p q k).mp mem
      exact False.elim (bad (ok p q k x y hx hy))

end Diagnostic
section Alternatives
variable [∀ k, DecidableEq (V k)]

private def agreeAt (left right : Report K V) (k : K) :=
  match left k,right k with
  | some x,some y => x == y
  | _,_ => true

private def merge (left right : Report K V) : Report K V :=
  fun k => (left k).orElse (fun _ => right k)

/-- Каждый шаг сохраняет только совместимые продолжения. Пустая ведомость
не фиксирует полей; пустой список вариантов не допускает продолжений. -/
def choices (keys : List K) (rows : Paragraph → List (Report K V)) :
    List Paragraph → Report K V → List (Report K V)
  | [], prior => [prior]
  | p :: rest, prior =>
    ((rows p).filter (fun row => keys.all (agreeAt prior row))).bind fun row =>
      choices keys rows rest (merge prior row)

private theorem merge_exact (keys : List K) (full : ∀ k, k ∈ keys) (o : Outcome K V)
    (left right : Report K V) :
    (keys.all (agreeAt left right) = true ∧ extendsReport o (merge left right)) ↔
      extendsReport o left ∧ extendsReport o right := by
  constructor
  · rintro ⟨ok,h⟩
    constructor
    · intro k v one
      exact h k v (by simp [merge,one,Option.orElse])
    · intro k v two
      cases one : left k with
      | none => exact h k v (by simp [merge,one,two,Option.orElse])
      | some x =>
        have same := List.all_eq_true.mp ok k (full k)
        simp [agreeAt,one,two] at same
        exact h k v (by simp [merge,one,same,Option.orElse])
  · rintro ⟨l,r⟩
    constructor
    · apply List.all_eq_true.mpr
      intro k _
      cases one : left k <;> cases two : right k <;> simp [agreeAt,one,two]
      exact (l _ _ one).symm.trans (r _ _ two)
    · intro k v eq
      cases one : left k with
      | none => exact r _ _ (by simpa [merge,one,Option.orElse] using eq)
      | some x =>
        have same : x = v := by simpa [merge,one,Option.orElse] using eq
        exact (l _ _ one).trans same

theorem choices_exact (keys : List K) (full : ∀ k, k ∈ keys)
    (rows : Paragraph → List (Report K V)) (ps : List Paragraph) (prior : Report K V) (o : Outcome K V) :
    (∃ row ∈ choices keys rows ps prior, extendsReport o row) ↔
      extendsReport o prior ∧ ∀ p ∈ ps, ∃ row ∈ rows p, extendsReport o row := by
  induction ps generalizing prior with
  | nil => simp [choices]
  | cons p rest ih =>
    constructor
    · rintro ⟨out,found,extendsOut⟩
      obtain ⟨row,accepted,found⟩ := (Composition.member_bind ..).mp found
      obtain ⟨member,ok⟩ := List.mem_filter.mp accepted
      obtain ⟨merged,more⟩ := (ih _).mp ⟨out,found,extendsOut⟩
      obtain ⟨start,here⟩ := (merge_exact keys full o prior row).mp ⟨ok,merged⟩
      exact ⟨start,fun q h => (List.mem_cons.mp h).elim (fun eq => eq ▸ ⟨row,member,here⟩) (more q)⟩
    · rintro ⟨start,all⟩
      obtain ⟨row,member,here⟩ := all p (.head _)
      obtain ⟨ok,merged⟩ := (merge_exact keys full o prior row).mpr ⟨start,here⟩
      obtain ⟨out,found,extendsOut⟩ := (ih _).mpr ⟨merged,fun q h => all q (.tail _ h)⟩
      exact ⟨out,(Composition.member_bind ..).mpr ⟨row,List.mem_filter.mpr ⟨member,ok⟩,found⟩,extendsOut⟩

theorem registry_choices_exact (keys : List K) (full : ∀ k, k ∈ keys)
    (rows : Paragraph → List (Report K V)) (parts : Paragraph → Family.Part H R (Outcome K V))
    (domain : Assessment H R → Prop) (possible : Assessment H R → Outcome K V → Prop)
    (a : Assessment H R)
    (coverage : ∀ p o, (∃ row ∈ rows p, extendsReport o row) ↔
      ((parts p).applies a → Composition.Witness (parts p).localModel ((parts p).inputs a) ((parts p).outcome o)))
    (o : Outcome K V) :
    Composition.Witness (Family.model parts domain possible) a o ↔ possible a o ∧
      ∃ row ∈ choices keys rows ParagraphReview.paragraphs (fun _ => none), extendsReport o row := by
  rw [Family.witness_iff,choices_exact keys full]
  simp [extendsReport,ParagraphReview.covers] at *
  exact fun _ => forall_congr' (fun p => (coverage p o).symm)

/-- Регрессионный пример для механизма выбора. Три независимых ограничения
на одно поле, у каждой пары есть общее значение. -/
private def numbers (p : Paragraph) : List (Report Unit (fun _ => Nat)) :=
  let fixed (n : Nat) : Report Unit (fun _ => Nat) := fun _ => some n
  match p with
  | ⟨.performance,⟨11,_⟩⟩ => [fixed 12,fixed 24]
  | ⟨.performance,⟨13,_⟩⟩ => [fixed 24,fixed 36]
  | ⟨.termination,⟨1,_⟩⟩ => [fixed 12,fixed 36]
  | _ => [fun _ => none]

private def survivors (ps : List Paragraph) :=
  (choices [()] numbers ps (fun _ => none)).map (fun row => row ())

#guard survivors [⟨.performance,11⟩,⟨.performance,13⟩] == [some 24]
#guard survivors [⟨.performance,11⟩,⟨.termination,1⟩] == [some 12]
#guard survivors [⟨.performance,13⟩,⟨.termination,1⟩] == [some 36]
#guard (survivors ParagraphReview.paragraphs).isEmpty

end Alternatives
end Obligations.Audit.ParagraphFields
