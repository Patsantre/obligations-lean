import Audit.BookLocalGlobalTable
namespace Obligations.Audit.BookLocalGlobal
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
open BookHelly
variable {H R O : Type} (parts : Paragraph → Family.Part H R O)
  (domain : Assessment H R → Prop) (possible : Assessment H R → O → Prop)
  (a : Assessment H R)

local notation "Out" => Subtype (possible a)
local notation "F" => Family.model parts domain possible

variable (os : List (Subtype (possible a))) (accept : Paragraph → Subtype (possible a) → Bool)
local notation "ps" => ParagraphReview.paragraphs
local notation "P" => obey parts possible a

theorem decision105 (full : ∀ o, o ∈ os) (correct : ∀ i o, accept i o = true ↔ P i o) :
    (checkPairs ps os accept && checkOp ps os accept) = true ↔ ∃ o, Witness F a o := by
  rw [all_iff]
  by_cases inh : Nonempty (Subtype (possible a))
  · rw [table_iff ps os accept ParagraphReview.covers full inh]
    simp only [correct]
  have empty : os = [] := by
    cases os with
    | nil => rfl
    | cons o _ => exact False.elim (inh ⟨o⟩)
  rw [empty]
  have zero : checkPairs ps [] accept = false := rfl
  simp only [zero,Bool.false_and]
  exact ⟨fun e => by contradiction,fun h => False.elim (inh ⟨h.choose⟩)⟩


def decideAll (xs : List O) (test : Paragraph → O → Bool) :=
  checkPairs ps xs test && checkOp ps xs test

theorem table105 (xs : List O) (test : Paragraph → O → Bool)
    (possible_iff : ∀ o, possible a o ↔ o ∈ xs)
    (correct : ∀ i (o : Subtype (possible a)), test i o.val = true ↔ P i o) :
    decideAll xs test = true ↔ ∃ o, Witness F a o := by
  rw [all_iff]
  constructor
  · intro good
    obtain ⟨pairs,op⟩ := Bool.and_eq_true _ _ |>.mp good
    have psOK : BookHelly.pairs P := by
      intro i j
      have h := List.all_eq_true.mp (List.all_eq_true.mp pairs i
        (ParagraphReview.covers _)) j (ParagraphReview.covers _)
      obtain ⟨o,m,e⟩ := List.any_eq_true.mp h
      let w : Out := ⟨o,(possible_iff _).mpr m⟩
      exact ⟨w,(correct i w).mp ((Bool.and_eq_true ..).mp e).1,
        (correct j w).mp ((Bool.and_eq_true ..).mp e).2⟩
    have make (x y z : Out) : ∃ w, ∀ i, majority P x y z i → P i w := by
      have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp op x.val
        ((possible_iff _).mp x.property)) y.val ((possible_iff _).mp y.property)) z.val
        ((possible_iff _).mp z.property)
      obtain ⟨o,m,e⟩ := List.any_eq_true.mp h
      let w : Out := ⟨o,(possible_iff _).mpr m⟩
      refine ⟨w,fun i hit => (correct i w).mp ?_⟩
      have q := List.all_eq_true.mp e i (ParagraphReview.covers _)
      unfold majority at hit
      simp only [←correct] at hit
      rcases hit with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩ <;> simpa [l,r] using q
    exact (all_iff ..).mp ((exact parts domain possible a
      ⟨fun x y z => (make x y z).choose,fun i x y z => (make x y z).choose_spec i⟩).mpr psOK)
  rintro ⟨w,g⟩
  have yes (i : Paragraph) := (correct i w).mpr (g i)
  have m := (possible_iff _).mp w.property
  simp only [decideAll,checkPairs,checkOp,blend,Bool.and_eq_true,List.all_eq_true,List.any_eq_true]
  exact ⟨fun i _ j _ => ⟨_,m,yes i,yes j⟩,fun _ _ _ _ _ _ => ⟨_,m,fun i _ => by simp [yes i]⟩⟩

end Obligations.Audit.BookLocalGlobal
