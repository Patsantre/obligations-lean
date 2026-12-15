import Audit.BookSparseTogether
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

def link (i j : I) :=
  decide ((es i).tag .surviving = (es j).tag .surviving) ||
  decide (fieldsOf (es i).s.filing = fieldsOf (es j).s.filing)

theorem link_exact (i j : I) : link es i j = true ↔ edge es i j := by
  simp [link,edge,fields_exact]

-- Keep the computed rows when the relation is applied repeatedly.
structure Rows (α : Type) where
  query : α → α → Bool

@[noinline] def rows : List I → Rows I
  | [] => ⟨link es⟩
  | k :: ks =>
    let rel := (rows ks).query
    let incoming := ids.filter fun i => rel i k
    let outgoing := ids.filter fun j => rel k j
    ⟨fun i j => (decide (i ∈ incoming) && decide (j ∈ outgoing)) || rel i j⟩

def closure (ks : List I) := (rows es ids ks).query

theorem grow (all : ∀ i, i ∈ ids) (k : I) (ks : List I) (i j : I) :
    closure es ids (k::ks) i j = true ↔
      (closure es ids ks i k = true ∧ closure es ids ks k j = true) ∨
      closure es ids ks i j = true := by
  simp [closure,rows,List.mem_filter,all]

end Payments
end Obligations.Audit.BookFill.Sparse
