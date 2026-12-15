import Audit.BookReplaySlots
namespace Obligations.Audit.BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (d : Case Id Party r)
local notation "D" => rest d.terms d.rows
local notation "R" => refsAt (location d.p d.cut d.day D)
local notation "W" => whole d.p d.out d.a d.b d.other d.cut d.day d.amount D
local notation "F" => BookColumns.book R W
local notation "A" => fun xs => assess (stamp d.cut d.day xs) r
set_option maxHeartbeats 1500000
local notation "U" => index R (paragraph Tag.suit,())
local notation "M" => registry R (BookColumns.plan R W) (domain (histories d.cut d.day) r)
local notation "L" => fun xs => lo d.amount (summaryOf d.out d.cut d.day xs)

theorem change_sheet (o : Full d.V) (h : common R F ((A) []) o)
    (xs : Lawsuits Id Party) :
    common R F ((A) xs) (setSurviving o ((L) xs)) ∧
    ∀ k, read (setSurviving o ((L) xs)) k = some ((planOf d).low xs k) := by
  have accept := (BookColumns.joint R W (stamp d.cut d.day []) r _).mp h
  obtain ⟨core,extra⟩ := (whole_exact d.p d.out d.a d.b d.other d.cut d.day d.amount D [] r o).mp accept
  obtain ⟨matched,_,_,eq⟩ := (exact_result _ _ _ _ _ _ _ _ _ _ d.ord _).mp core
  have fit := (fits_iff d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms [] r d.rows o).mp extra
  have recEq : read (setSurviving o ((L) xs)) = record d.p d.a d.b d.other ((L) xs) := by
    funext k
    cases k <;> first | rfl | exact congrFun eq _
  constructor
  · apply (BookColumns.joint R W (stamp d.cut d.day xs) r _).mpr
    apply (whole_exact d.p d.out d.a d.b d.other d.cut d.day d.amount D xs r _).mpr
    exact ⟨(exact_result _ _ _ _ _ _ _ _ _ _ d.ord _).mpr
      ⟨matched,_,(endpoints d.cut d.day d.amount _ (summary_ok d.out d.cut d.day xs).2).1,recEq⟩,
      (fits_iff d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms xs r d.rows _).mpr
        (static_move d.fixed d.terms [] xs r o _ fit)⟩
  intro k
  rw [recEq]
  cases k <;> rfl

theorem off_suit (q : Paragraph) (h : q ≠ paragraph .suit) : index R (q,()) ≠ U := by
  intro hit
  have e : leader q = paragraph .suit := congrArg (number R) hit
  exact h (selected q .suit ((no_extra_alias q).symm.trans (congrArg selectTag e))).symm

theorem query_stable (xs : Lawsuits Id Party) (q : Paragraph) (h : q ≠ paragraph .suit) :
    query d xs q = query d [] q := by
  have eq := (source_stable d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows
    d.fixed _ (off_suit d q h)).1 xs []
  have e : inputs R F ((A) xs) (index R (q,())) = inputs R F ((A) []) (index R (q,())) := by
    let b := inputs R F ((A) xs) (index R (q,()))
    exact congrArg (fun x => Assessment.mk x b.cut b.knownThrough b.reading) eq
  exact congrArg (fun b => (⟨_,(F).args (index R (q,())),b⟩ : Question)) e

end Obligations.Audit.BookFill.Identity
