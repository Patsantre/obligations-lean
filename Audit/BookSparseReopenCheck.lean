import Audit.BookSparsePriorAtlas
import Audit.BookSparseReopenAtlas
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}
namespace Revision
variable (rows : I → Entry K V) (required : Question → Prop) (base : Question → Reply)
local notation "Q" => fun i => Entry.ask (rows i)
open BookSuretyPayment Intake Intake.OriginTrace Intake.OriginTrace.Capital
variable (P B : Type) [DecidableEq P] [DecidableEq B] (k : Desk.Register)
    (rule : PolicyByFacts) (prev : Selection)


variable {T : Type} (ps : I → Fragment K V T sarbash)
local notation "Old" => changeLaw prev base

theorem free_registry :
    ∃ rule base, (∀ p, Atlas.serves P B k rule (changeLaw p base)) ∧
      ∀ {I K T : Type} {V : K → Type} (ps : I → Fragment K V T sarbash) required prev,
      revised required base P B k rule prev ps ↔
        ∀ ids : List (Index ps), solves (entries ps)
          (lock (flexibleLocks P rule) (fun q => q ∈ relevant (entries ps) required ids))
          (changeLaw prev base) (fun i => i ∈ ids) := by
  obtain ⟨law,_,each,_⟩ := Atlas.universal P
  obtain ⟨policy,all⟩ := each B k
  refine ⟨policy,_,all,?_⟩
  intro I K T V plans req p
  have ok : sound (changeLaw p (applyContext law policy)) := by
    obtain ⟨_,_,a,_⟩ := all p
    exact a
  exact (reopen _ _ _ _ _ _ _ _ all).trans (finite_locks _ _ _ ok _)

open Payments Payments.Prior
theorem payment (all : ∀ p, Atlas.serves P B k rule (changeLaw p base))
    (es : I → Episode T) (hold : Request → Bool) :
    revised (untouched es hold) base P B k rule prev (Payments.plans es) ↔
      Payments.Prior.feasible es hold prev := by
  rw [← fixed_rule es hold prev P B k rule base all]
  constructor
  · rintro ⟨g,o,h,run,_,keep,_⟩
    exact ⟨g,o,h,run,keep⟩
  rintro ⟨g,o,⟨_,_,safe,_⟩,run,keep⟩
  apply (reopen _ _ _ _ _ _ _ _ all).mpr
  apply (joined_exact ..).mp
  refine ⟨g,o,safe,?_,run⟩
  rintro q (fixed|pin)
  · exact keep q (fun e => (fixed.2 e).elim)
  exact keep q pin
end Revision
end Obligations.Audit.BookFill.Sparse
