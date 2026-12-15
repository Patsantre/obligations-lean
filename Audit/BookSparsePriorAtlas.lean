import Audit.BookSparseRetain
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

namespace Payments
open BookChronology SuretyConsistency Intake.OriginTrace Intake.OriginTrace.Capital
open Surety (PaymentSplit)
variable {T : Type}

namespace Prior
variable (es : I → Episode T) (hold : Request → Bool) (prev : Selection)

variable (P B : Type) [DecidableEq P] [DecidableEq B] (k : Intake.Desk.Register)

def preserves (rule : PolicyByFacts) (old : Question → Reply) :=
  ∃ g o, Atlas.serves P B k rule g ∧ runs (plans es) g o ∧
    ∀ q, untouched es hold q → g q = old q

theorem fixed_rule (rule : PolicyByFacts) (base : Question → Reply)
    (all : ∀ p, Atlas.serves P B k rule (changeLaw p base)) :
    preserves es hold P B k rule (changeLaw prev base) ↔ feasible es hold prev := by
  constructor
  · rintro ⟨g,o,⟨_,_,safe,_⟩,run,keep⟩
    exact necessary es hold prev g safe o run (retained es hold prev base g keep)
  have safe (p) : sound (changeLaw p base) := by
    obtain ⟨_,_,s,_⟩ := all p
    exact s
  intro h
  obtain ⟨p,o,run,keep⟩ := restore es hold prev base safe h
  exact ⟨_,o,all p,run,keep⟩

theorem before_cases :
    ∃ rule base, (∀ p, Atlas.serves P B k rule (changeLaw p base)) ∧
      ∀ {I T : Type} (es : I → Episode T) hold prev,
        preserves es hold P B k rule (changeLaw prev base) ↔ feasible es hold prev := by
  obtain ⟨law,_,each,_⟩ := Atlas.universal P
  obtain ⟨rule,all⟩ := each B k
  exact ⟨rule,_,all,fun es hold prev => fixed_rule es hold prev P B k rule _ all⟩

theorem free : feasible es (fun _ => false) prev ↔ compatible es P B k := by
  rw [together]
  rfl

theorem forget (h : feasible es hold prev) : criterion es := by
  obtain ⟨n,b,same⟩ := (intervals_exact ..).mpr h.2
  exact ⟨h.1,(intervals_exact ..).mp ⟨n,fun i => ((bounds ..).mp (b i)).1,same⟩⟩
end Prior
end Payments
end Obligations.Audit.BookFill.Sparse
