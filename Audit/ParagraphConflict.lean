import Audit.ChoiceLossBook
import Audit.ParagraphReview

namespace Obligations.Audit.ParagraphConflict
open Consistency Paragraphs

variable {O : Type} (xs : List O) (check : O → Paragraph → Option Bool)

private def survives (ps : List Paragraph) : Bool :=
  xs.any fun o => ps.all fun p => check o p != some false

private theorem survives_exact (ps : List Paragraph) :
    survives xs check ps = true ↔ ∃ o ∈ xs, ∀ p ∈ ps, check o p ≠ some false := by
  simp [survives,List.any_eq_true,List.all_eq_true]

private def shrink (kept : List Paragraph) : List Paragraph → List Paragraph
  | [] => kept
  | p :: rest =>
    if survives xs check (kept ++ rest) then shrink (p :: kept) rest else shrink kept rest

/-- none означает, что есть ещё не исключённый исход. Пустое ядро возможно,
когда сам перечень исходов пуст. -/
def core : Option (List Paragraph) :=
  if survives xs check ParagraphReview.paragraphs then none
  else some (shrink xs check [] ParagraphReview.paragraphs)

private def essential (ps : List Paragraph) (p : Paragraph) :=
  ∃ o ∈ xs, ∀ q ∈ ps, q ≠ p → check o q ≠ some false

private theorem shrink_spec (kept rest : List Paragraph)
    (dead : survives xs check (kept ++ rest) = false)
    (needed : ∀ p ∈ kept, essential xs check (kept ++ rest) p) :
    let result := shrink xs check kept rest
    survives xs check result = false ∧ ∀ p ∈ result, essential xs check result p := by
  induction rest generalizing kept with
  | nil => simpa [shrink] using And.intro dead needed
  | cons p rest ih =>
    simp only [shrink]
    split
    next live =>
      apply ih
      · cases eq : survives xs check ((p :: kept) ++ rest) with
        | false => rfl
        | true =>
          obtain ⟨o,mem,ok⟩ := (survives_exact ..).mp eq
          have alive := (survives_exact xs check (kept ++ p :: rest)).mpr ⟨o,mem,fun q hq => ok q
            (by simpa [ChoiceLossBook.mem_append,List.mem_cons,or_assoc,or_comm,or_left_comm] using hq)⟩
          simp [dead] at alive
      · intro q hq
        have reorder (r : Paragraph) : r ∈ (p :: kept) ++ rest ↔ r ∈ kept ++ (p :: rest) := by
          simp [ChoiceLossBook.mem_append,List.mem_cons,or_assoc,or_comm,or_left_comm]
        rcases List.mem_cons.mp hq with rfl | old
        · obtain ⟨o,mem,ok⟩ := (survives_exact ..).mp live
          refine ⟨o,mem,fun r hr diff => ok r ?_⟩
          simpa [ChoiceLossBook.mem_append,List.mem_cons,diff] using hr
        · obtain ⟨o,mem,ok⟩ := needed q old
          exact ⟨o,mem,fun r hr => ok r ((reorder r).mp hr)⟩
    next no =>
      apply ih _ (by simpa using no)
      intro q hq
      obtain ⟨o,mem,ok⟩ := needed q hq
      refine ⟨o,mem,fun r hr => ok r ?_⟩
      rcases (ChoiceLossBook.mem_append ..).mp hr with left | right
      · exact (ChoiceLossBook.mem_append ..).mpr (Or.inl left)
      · exact (ChoiceLossBook.mem_append ..).mpr (Or.inr (.tail _ right))

theorem core_spec (found : core xs check = some ps) :
    (∀ o ∈ xs, ∃ p ∈ ps, check o p = some false) ∧
    ∀ p ∈ ps, ∃ o ∈ xs, ∀ q ∈ ps, q ≠ p → check o q ≠ some false := by
  unfold core at found
  split at found
  · contradiction
  next dead =>
    cases found
    obtain ⟨noneLeft,needed⟩ := shrink_spec xs check [] ParagraphReview.paragraphs
      (by simpa using dead) (by simp)
    refine ⟨?_,needed⟩
    intro o mem
    apply Classical.byContradiction
    intro no
    have alive := (survives_exact xs check _).mpr ⟨o,mem,fun p hp bad => no ⟨p,hp,bad⟩⟩
    simp [noneLeft] at alive

theorem core_none : core xs check = none ↔ ∃ o, o ∈ ParagraphReview.remaining xs check := by
  simp only [core]
  split
  next live =>
    obtain ⟨o,mem,ok⟩ := (survives_exact ..).mp live
    simp [show ∃ o, o ∈ ParagraphReview.remaining xs check from
      ⟨o,(ParagraphReview.remaining_exact ..).mpr ⟨mem,fun p => ok p (ParagraphReview.covers p)⟩⟩]
  next dead =>
    simp only [Option.some_ne_none,false_iff]
    rintro ⟨o,mem⟩
    obtain ⟨belongs,ok⟩ := (ParagraphReview.remaining_exact ..).mp mem
    exact dead ((survives_exact ..).mpr ⟨o,belongs,fun p _ => ok p⟩)

/-- При полном перечне исходов и обоснованных отрицательных ответах
каждый возможный исход опровергает применимый параграф из найденного ядра. -/
theorem excludes_witness (parts : Paragraph → Family.Part H R O)
    (domain : Assessment H R → Prop) (possible : Assessment H R → O → Prop)
    (a : Assessment H R) (complete : ∀ o, possible a o → o ∈ xs)
    (fail : ∀ o ∈ xs, ∀ p, check o p = some false → (parts p).applies a ∧
      ¬ Composition.Witness (parts p).localModel ((parts p).inputs a) ((parts p).outcome o))
    (found : core xs check = some ps) :
    (∀ o, possible a o → ∃ p ∈ ps, (parts p).applies a ∧
      ¬ Composition.Witness (parts p).localModel ((parts p).inputs a) ((parts p).outcome o)) ∧
    ¬ ∃ o, Composition.Witness (Family.model parts domain possible) a o := by
  have rejects (o : O) (legal : possible a o) := (core_spec xs check found).1 o (complete o legal)
  constructor
  · intro o legal
    obtain ⟨p,mem,no⟩ := rejects o legal
    exact ⟨p,mem,fail o (complete o legal) p no⟩
  · rintro ⟨o,w⟩
    obtain ⟨legal,all⟩ := (Family.witness_iff ..).mp w
    obtain ⟨p,_,no⟩ := rejects o legal
    obtain ⟨active,bad⟩ := fail o (complete o legal) p no
    exact bad (all p active)

/-- Техническая проверка случая, в котором каждая пара условий совместима. -/
private def triple (n : Nat) : Paragraph → Option Bool
  | ⟨.performance,⟨11,_⟩⟩ => some (n != 36)
  | ⟨.performance,⟨13,_⟩⟩ => some (n != 12)
  | ⟨.termination,⟨1,_⟩⟩ => some (n != 24)
  | _ => none

#guard (core [12,24,36] triple).map List.length == some 3
#guard (core ([] : List Nat) triple).map List.length == some 0
#guard (core [none,some false,some true] (ParagraphReview.selectionReview (some false))).isNone
#guard (core [none,some true] (ParagraphReview.selectionReview (some false))).map List.length == some 1

end Obligations.Audit.ParagraphConflict
