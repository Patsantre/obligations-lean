import Audit.BookVersionsCatalogCheck
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment
namespace Catalog
variable (src : I → Source P r) (held : I → Bool)
local notation "Lock" => fun i => held i = true
local notation "Rows" => fun i => row (src i) (held i)

def couple (i j : I) (b : Bool) := if b then j else i

theorem certified_failure (a : ∀ i, anchored (src i)) (ids : List I) (i j : I) (c : Clash)
    (hit : diagnose Rows ids = some (i,j,c)) :
    i ∈ ids ∧ j ∈ ids ∧ i ≠ j ∧ evidence ((Rows) i) ((Rows) j) c ∧
      ¬reconciled (src ∘ couple i j) ((Lock) ∘ couple i j) := by
  have spec := diagnosis Rows ids
  rw [hit] at spec
  have bad := incompatible (x := (Rows) i) (y := (Rows) j) (c := c) spec.2.2
  refine ⟨spec.1,spec.2.1,?_,spec.2.2,?_⟩
  · intro eq
    subst j
    apply bad
    exact ⟨fun _ _ _ e f => Option.some.inj (e.symm.trans f),
      fun _ _ _ e f => Option.some.inj (e.symm.trans f)⟩
  rintro ⟨next,h,law⟩
  have must := must_agree _ _ next h law
  have ok := (rows_exact (src ∘ couple i j) (held ∘ couple i j) (fun k => a _)).mpr must
  exact bad (ok false true)

end Catalog

end Obligations.Audit.BookFill.Versions
