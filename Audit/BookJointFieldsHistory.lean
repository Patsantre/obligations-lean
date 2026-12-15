import Audit.BookJointFieldsRules
import Audit.BookReplaySheet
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

theorem active105 (b : Assessment (Lawsuits Id Party) Unit) (_ : (ScopeD) b)
    (i : Paragraph × Unit) : (PlanD).active i b = true := by
  rcases i with ⟨q,_⟩
  exact BookFill.active d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows q b

theorem stable105 (w : FullW) (xs ys : Lawsuits Id Party) (q : Paragraph)
    (h : q ≠ paragraph .suit) :
    BookGround.pick R PlanD mark r w (B xs) (index R (q,())) =
    BookGround.pick R PlanD mark r w (B ys) (index R (q,())) := by
  have eq := (source_stable d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows
    d.fixed _ (off_suit d q h)).1 xs ys
  have e : inputs R F (assess (B xs) r) (index R (q,())) =
      inputs R F (assess (B ys) r) (index R (q,())) := by
    let b := inputs R F (assess (B xs) r) (index R (q,()))
    exact congrArg (fun x => Assessment.mk x b.cut b.knownThrough b.reading) eq
  exact congrArg (fun t : Label R PlanD T (.inr (index R (q,()))) =>
    w ⟨.inr (index R (q,())),t⟩) e

theorem status105 (k : KeyD) (x y : Answer R F U)
    (hit : ((PlanD).write (paragraph .suit,()) x k).isSome) :
    ((PlanD).write (paragraph .suit,()) y k).isSome := by
  cases k with
  | inl k => cases k <;> exact hit
  | inr => exact hit

end Obligations.Audit.BookJointFields
