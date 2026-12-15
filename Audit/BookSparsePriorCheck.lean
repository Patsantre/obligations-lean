import Audit.BookSparsePriorAtlas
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

def consistent :=
  ids.all fun i => ids.all fun j =>
    decide (closure es ids ids i j = true → floorAt es hold prev i ≤ ceilingAt es hold prev j)

theorem consistent_exact (cover : ∀ i, i ∈ ids) :
    consistent es hold prev ids = true ↔
      overlaps (edge es) (floorAt es hold prev) (ceilingAt es hold prev) := by
  simp only [consistent,List.all_eq_true,decide_eq_true_eq,reach es ids cover]
  exact ⟨fun h i j => h i (cover i) j (cover j),fun h i _ j _ => h i j⟩

inductive Verdict where
  | conflict | revise | accepted
  deriving DecidableEq, Repr

def diagnose : Verdict :=
  if check es ids then
    if consistent es hold prev ids then .accepted else .revise
  else .conflict

theorem diagnose_exact (cover : ∀ i, i ∈ ids) :
    (diagnose es hold prev ids = .conflict ↔ ¬criterion es) ∧
    (diagnose es hold prev ids = .revise ↔ criterion es ∧ ¬feasible es hold prev) ∧
    (diagnose es hold prev ids = .accepted ↔ feasible es hold prev) := by
  by_cases ok : criterion es
  · have eq := (check_exact es ids cover).mpr ok
    simp [diagnose,eq,ok,feasible,ok.1,consistent_exact es hold prev ids cover]
    split <;> simp
  have no := mt (check_exact es ids cover).mp ok
  have fail := mt (forget es hold prev) ok
  simp [diagnose,no,ok,fail]
end Prior
end Payments
end Obligations.Audit.BookFill.Sparse
