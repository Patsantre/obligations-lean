import Audit.BookSparseReach
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

namespace Payments
open BookChronology SuretyConsistency Intake.OriginTrace Intake.OriginTrace.Capital
open Surety (PaymentSplit)
variable {T : Type}

variable [DecidableEq I] [DecidableEq T] (es : I → Episode T) (ids : List I)

def fixedFields := [Field.credit,.excess,.repeated]
theorem field_spec (k : Field) : k ∈ fixedFields ↔ k ≠ .surviving := by
  cases k <;> simp [fixedFields]

def check : Bool :=
  let same := closure es ids ids
  ids.all fun i =>
    decide ((es i).s.last = some (total (es i)).creditedFromSurety) &&
    ids.all fun j =>
      (fixedFields.all fun k =>
        decide ((es i).tag k = (es j).tag k →
          BookChronology.sheet (total (es i)) 0 k = BookChronology.sheet (total (es j)) 0 k)) &&
      decide (same i j = true → low es i ≤ high es j)

theorem check_exact (all : ∀ i, i ∈ ids) : check es ids = true ↔ criterion es := by
  simp only [check,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,field_spec,reach _ _ all]
  constructor
  · intro h
    exact ⟨⟨fun i => (h i (all i)).1,fun i j => ((h i (all i)).2 j (all j)).1⟩,
      fun i j => ((h i (all i)).2 j (all j)).2⟩
  rintro ⟨⟨cash,fields⟩,ok⟩ i _
  exact ⟨cash i,fun j _ => ⟨fields i j,ok i j⟩⟩

theorem check105 (all : ∀ i, i ∈ ids) (P B : Type) [DecidableEq P] [DecidableEq B]
    (k : Intake.Desk.Register) :
    check es ids = true ↔ compatible es P B k :=
  (check_exact _ _ all).trans (together ..).symm
end Payments
end Obligations.Audit.BookFill.Sparse
