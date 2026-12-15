import Audit.BookJointFieldsMix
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

abbrev Extras := ∀ j : d.X, Option (d.V j)
noncomputable def extras (w : FullW) : Extras d := fun j => snapshot d mark w [] (.inr j)

theorem extraForward (w y : FullW) (ok : Sol w) (good : Sol y)
    (same : ∀ b q, q ≠ paragraph .suit →
      BookGround.pick R PlanD mark r w b (index R (q,())) =
      BookGround.pick R PlanD mark r y b (index R (q,())))
    (xs ys : Lawsuits Id Party) (j : d.X) (v : d.V j)
    (given : snapshot d mark w xs (.inr j) = some v) :
    snapshot d mark y ys (.inr j) = some v := by
  obtain ⟨b,hb,_,⟨q,_⟩,_,x,found,hit⟩ :=
    (BookGround.publish_exact R PlanD mark r ScopeD w ok _ _ _).mp given
  by_cases e : q = paragraph .suit
  · subst q
    contradiction
  have eq : b = B b.history := hb
  rw [eq] at found
  apply (BookGround.publish_exact R PlanD mark r ScopeD y good _ _ _).mpr
  exact ⟨B ys,rfl,rfl,(q,()),active105 d (B ys) rfl (q,()),x,
    (same (B ys) q e).symm.trans ((stable105 d mark w ys b.history q e).trans found),hit⟩

theorem extrasEqual (w y : FullW) (ok : Sol w) (good : Sol y)
    (same : ∀ b q, q ≠ paragraph .suit →
      BookGround.pick R PlanD mark r w b (index R (q,())) =
      BookGround.pick R PlanD mark r y b (index R (q,())))
    (xs : Lawsuits Id Party) (j : d.X) :
    snapshot d mark w xs (.inr j) = extras d mark y j := by
  cases h : snapshot d mark w xs (.inr j) with
  | some v => exact (extraForward d mark w y ok good same xs [] j v h).symm
  | none =>
    unfold extras
    cases e : snapshot d mark y [] (.inr j) with
    | none => rfl
    | some v =>
      have bad := extraForward d mark y w good ok (fun b q ne => (same b q ne).symm) [] xs j v e
      rw [h] at bad
      contradiction

end Obligations.Audit.BookJointFields
