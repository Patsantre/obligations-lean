import Audit.BookSparsePriorRobust
import Audit.BookSparsePriorTests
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

variable [DecidableEq I] [DecidableEq T] (ids : List I)

def every :=
  check es ids && ids.all fun i => ids.all fun j =>
    decide (closure es ids ids i j = true →
      fieldsOf (ask es i) ≠ fieldsOf (ask es j) → worstLower es hold i ≤ worstUpper es hold j)

theorem every_exact (cover : ∀ i, i ∈ ids) :
    every es hold ids = true ↔ ∀ p, feasible es hold p := by
  simp only [every,Bool.and_eq_true,check_exact es ids cover,List.all_eq_true,
    decide_eq_true_eq,reach es ids cover,Ne,fields_exact]
  constructor
  · rintro ⟨ok,test⟩
    exact (robust es hold).mpr ⟨ok.1,fun i j => test i (cover i) j (cover j)⟩
  intro all
  exact ⟨forget es hold minimum (all minimum),fun i _ j _ => ((robust es hold).mp all).2 i j⟩

theorem universal_check (P B : Type) [DecidableEq P] [DecidableEq B] (k : Intake.Desk.Register) :
    ∃ rule base, (∀ p, Atlas.serves P B k rule (changeLaw p base)) ∧
      ∀ {I T : Type} [DecidableEq I] [DecidableEq T] (es : I → Episode T)
        (hold : Request → Bool) (ids : List I), (∀ i, i ∈ ids) →
        (every es hold ids = true ↔ ∀ p, preserves es hold P B k rule (changeLaw p base)) := by
  obtain ⟨rule,base,all,e⟩ := before_cases P B k
  refine ⟨rule,base,all,?_⟩
  intro I T _ _ es hold ids cover
  simp only [every_exact es hold ids cover,e es hold]

open Chain
example : every (sequence 2) middle nodes = false := by decide
example : every (sequence 2) (fun _ => false) nodes = true := by decide
example : every (fun _ : Node => item 1 0 10) frozen nodes = true := by decide
end Prior
end Payments
end Obligations.Audit.BookFill.Sparse
