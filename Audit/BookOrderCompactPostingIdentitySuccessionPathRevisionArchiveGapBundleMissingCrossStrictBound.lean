import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossStrict
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Posting
open Refunds
namespace IdentityCheck
namespace Succession
namespace Path
namespace Revision
namespace Archive
namespace Gap
namespace Bundle
namespace Missing
namespace Cross


namespace RecordBook
variable {I : Type} (ed : I → Edition P)

theorem tableOfUnique
    (one : ∀ x a b, emitted ed x a → emitted ed x b → a = b) :
    ∃ table, exactRecord ed table := by
  let _ : ∀ x, Decidable (∃ z, emitted ed x z) := fun _ => Classical.propDecidable _
  refine ⟨fun x => if h : ∃ z, emitted ed x z then some (Classical.choose h) else none,?_⟩
  intro x z
  dsimp only
  split
  · rename_i h
    have chosen := Classical.choose_spec h
    constructor
    · intro e
      exact (Option.some.inj e) ▸ chosen
    exact fun m => congrArg some (one _ _ _ chosen m)
  rename_i h
  exact ⟨by intro e; contradiction, fun m => False.elim (h ⟨z,m⟩)⟩
end RecordBook

namespace Family
open RecordBook
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable {I : Type} (cs : I → Packet P) (ids : List I) (start : I)
variable [DecidableEq (Source files)]


def recorded (xs : List I) := RecordBook.uniform (books (subset cs xs)) (sides (members xs))

theorem allRecorded :
    (∃ table, exactRecord (books cs) table) ↔ ∀ i j, recorded cs [i,j] = true := by
  have law (xs : List I) := RecordBook.uniform_exact (books (subset cs xs)) _
    (sides_all _ (members_all xs))
  constructor
  · rintro ⟨table,h⟩ i j
    apply (law [i,j]).mpr
    apply tableOfUnique
    have lift (x : Coordinate) (z : Slot P)
        (u : emitted (books (subset cs [i,j])) x z) : table x = some z := by
      obtain ⟨⟨k,t⟩,c,m,v⟩ := u
      exact (h x z).mpr ⟨(k.val,t),c,m,v⟩
    exact fun x y z u v => Option.some.inj ((lift x y u).symm.trans (lift x z v))
  intro tests
  apply tableOfUnique
  rintro x y z ⟨⟨i,b⟩,c,m,u⟩ ⟨⟨j,d⟩,e,n,v⟩
  obtain ⟨table,h⟩ := (law [i,j]).mp (tests i j)
  have a := (h x y).mpr ⟨(⟨i,.head _⟩,b),c,m,u⟩
  have t := (h x z).mpr ⟨(⟨j,.tail _ (.head _)⟩,d),e,n,v⟩
  exact Option.some.inj (a.symm.trans t)

theorem strictCriterion (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es) :
    (∃ f, joint files watch eqs js qs es cs f ∧ ∃ table, exactRecord (books cs) table) ↔
      (∀ xs : List I, xs.length ≤ limit files watch eqs js qs es cs start →
        passesSlice files watch eqs js qs es cs xs = true) ∧ ∀ i j, recorded cs [i,j] = true := by
  rw [← finiteCriterion _ _ _ _ _ _ _ _ cj cq ce,← allRecorded]
  constructor
  · rintro ⟨f,u,v⟩
    exact ⟨⟨f,u⟩,v⟩
  rintro ⟨⟨f,u⟩,v⟩
  exact ⟨f,u,v⟩
end Family

end Cross
end Missing
end Bundle
end Gap
end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
