import Audit.BookGroundStrong
import Audit.BookCoherenceExistence
namespace Obligations.Audit.BookGround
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

theorem full105 :
    certified R Plan mark r (histories cut day) ↔
      BookCoherence.uniform R Plan mark r (histories cut day) := by
  apply BookGround.exact
  · exact ⟨stamp cut day [],rfl⟩
  rintro h _ ⟨n,_⟩
  exact BookFill.active p B a b other cut day amount terms rows n h

theorem raw105 (run : p.post = .ok out) (before : due p p.opening = .ok a)
    (after : due p (first p) = .ok b) (ord : b ≤ a)
    (now : (B).file.collectiblePrincipal day p.demand none p.imputation = .ok amount)
    (fixed : staticRows rows) :
    certified R Plan mark q.reading (histories cut day) ↔
      works R Plan (histories cut day) q.reading ∧ ranges out cut day amount onDay d mark := by
  rw [full105]
  exact raw_exact p q terms b other a out cut day amount onDay d rows mark run before after ord now fixed

end Obligations.Audit.BookGround
