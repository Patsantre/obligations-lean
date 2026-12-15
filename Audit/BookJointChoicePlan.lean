import Audit.BookJointChoiceBundle
namespace Obligations.Audit.BookJointChoice
open BookText ParagraphFields
variable {E J : Type}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open BookFill BookFill.Documents
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Party : Type}
variable [DecidableEq Party]
  (p : ConsecutivePayments String Party) (q : BookSanctions.Case String Party)
  (terms : Terms) (xs : Lawsuits String Party)
variable (b other : Nat) (c : BookPayments.Contract) (a : Nat)
  (out : PostedPayments String Party) (cut : Moment) (day amount : Nat)

variable (onDay : Nat) (d : Surety.Distribution) {X : Type} {V : X → Type}
  (rows : Supply String Party V missing)
local notation "B" => receive out onDay d
local notation "D" => rest terms rows
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D


variable {T : Type} (mark : Assessment (Lawsuits String Party) Unit → (BookSuretyPayment.Key ⊕ X) → T)

variable (r : Profile)
local notation "Plan" => BookColumns.plan R W
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192



variable {Person Deal : Type} [DecidableEq Person] [DecidableEq Deal]

theorem exact105 (base : (BookCoherence.World R Plan T) → Content (BookText.Event Person Deal) → Prop)
  (facts : (BookCoherence.World R Plan T) → Subtype (@histories String Party cut day) → Person → Deal → Situation → Prop)
  (cases : (BookCoherence.World R Plan T) → J → Docket Person (BookText.Event Person Deal))

 :
    (BookGround.certified R Plan mark r (histories cut day) ∧
     ∃ w, BookGround.fits R Plan mark r (histories cut day) w ∧
       together (base w) (facts w) (cases w)) ↔
      BookCoherence.uniform R Plan mark r (histories cut day) ∧
      ∃ w, BookGround.fits R Plan mark r (histories cut day) w ∧
        ∀ js, solve (List.map (joined (base w) (facts w) (cases w)) js) ≠ [] := by
  rw [BookGround.full105]
  simp only [finiteEvidence]

end Obligations.Audit.BookJointChoice
