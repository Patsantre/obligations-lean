import Audit.BookJointFieldsLedger
namespace Obligations.Audit.BookJointFields
open BookFill BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (d : Case Id Party r)
local notation "D" => rest d.terms d.rows
local notation "R" => refsAt (location d.p d.cut d.day D)
local notation "W" => whole d.p d.out d.a d.b d.other d.cut d.day d.amount D
local notation "F" => BookColumns.book R W
local notation "AssessD" => fun xs => assess (stamp d.cut d.day xs) r
set_option maxHeartbeats 1500000
local notation "U" => index R (paragraph Tag.suit,())
local notation "M" => registry R (BookColumns.plan R W) (domain (histories d.cut d.day) r)
local notation "L" => fun xs => lo d.amount (summaryOf d.out d.cut d.day xs)

open BookCoherence
local notation "PlanD" => BookColumns.plan R W
local notation "ScopeD" => histories d.cut d.day

variable {T : Type} (mark : Assessment (Lawsuits Id Party) Unit → (BookSuretyPayment.Key ⊕ d.X) → T)
local notation "Upper" => fun xs => hi d.amount (summaryOf d.out d.cut d.day xs)
local notation "B" => stamp d.cut d.day

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
local notation "Sol" => BookGround.fits R PlanD mark r ScopeD
local notation "KeyD" => BookSuretyPayment.Key ⊕ d.X
local notation "Req" => Subtype (@histories Id Party d.cut d.day) × (Paragraph × Unit)
local notation "FullW" => World R PlanD T

noncomputable def mix (w y : FullW) : FullW := by
  letI : DecidableEq BookSuretyPayment.Key := fun a b => by cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)
  letI : DecidableEq (Slot R) := Classical.typeDecidableEq _
  rintro ⟨k|s,l⟩
  · cases k with
    | inr j => exact w ⟨.inl (.inr j),l⟩
    | inl k =>
      exact if k = .surviving then y ⟨.inl (.inl k),l⟩ else w ⟨.inl (.inl k),l⟩
  exact if s = U then y ⟨.inr s,l⟩ else w ⟨.inr s,l⟩

theorem mixPick (w y : FullW) (b : Assessment (Lawsuits Id Party) Unit)
    (q : Paragraph) (h : q ≠ paragraph .suit) :
    BookGround.pick R PlanD mark r (mix d w y) b (index R (q,())) =
      BookGround.pick R PlanD mark r w b (index R (q,())) := by
  simp only [BookGround.pick,mix,if_neg (off_suit d q h)]

theorem mixSuit (w y : FullW) (b : Assessment (Lawsuits Id Party) Unit) :
    BookGround.pick R PlanD mark r (mix d w y) b U =
      BookGround.pick R PlanD mark r y b U := by
  simp only [BookGround.pick,mix,if_pos rfl,if_true]

theorem mixed (w y : FullW) (ok : Sol w) (good : Sol y) :
    Sol (mix d w y) := by
  rintro b hb ⟨q,_⟩ on
  by_cases e : q = paragraph .suit
  · subst q
    obtain ⟨x,hit,valid,write⟩ := good b hb (paragraph .suit,()) on
    refine ⟨x,(mixSuit d mark w y b).trans hit,valid,?_⟩
    rintro (k|k) v row
    · cases k <;> first | contradiction | exact write _ _ row | skip
      obtain ⟨z,_,_,g⟩ := ok b hb (paragraph .suit,()) on
      exact g (.inl .credit) v row
    contradiction
  obtain ⟨x,hit,valid,write⟩ := ok b hb (q,()) on
  refine ⟨x,(mixPick d mark w y b q e).trans hit,valid,?_⟩
  rintro (k|k) v row
  · cases k <;> first | exact write _ _ row | skip
    have quiet := (source_stable d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms
      d.rows d.fixed _ (off_suit d q e)).2 x
    exact False.elim (Option.noConfusion (quiet.symm.trans row))
  exact write _ _ row

end Obligations.Audit.BookJointFields
