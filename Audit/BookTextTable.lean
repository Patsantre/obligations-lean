import Audit.BookTextJoint
namespace Obligations.Audit.BookText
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


theorem compatible105 {Person Deal : Type}
  (base : BookCoherence.World R Plan T → Content (Event Person Deal) → Prop)
  (facts : BookCoherence.World R Plan T → Subtype (histories cut day) → Person → Deal → Situation → Prop)
  (ok : ∀ w, BookGround.fits R Plan mark r (histories cut day) w →
    ∀ c, base w c → Content.Respected policy c) :
    extended R Plan mark r (histories cut day) base facts ↔
    BookCoherence.uniform R Plan mark r (histories cut day) := by
  rw [conservative R Plan mark r (histories cut day) base facts ok]
  exact BookGround.full105 p terms b other a out cut day amount onDay d rows mark r

end Obligations.Audit.BookText
