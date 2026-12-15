import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossUniform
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


namespace Family
open RecordBook
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable {I : Type} (cs : I → Packet P) (ids : List I) (start : I)
variable [DecidableEq (Source files)]


def sharedArchive :=
  if RecordBook.uniform (books cs) (sides ids) then search files watch eqs js qs es cs ids start else []

theorem strict105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (all : ∀ i, i ∈ ids) (f : Source files → String) :
    f ∈ sharedArchive files watch eqs js qs es cs ids start ↔
      joint files watch eqs js qs es cs f ∧ ∃ table, exactRecord (books cs) table := by
  rw [← search105 _ _ _ _ _ _ _ _ start cj cq ce all,
    ← RecordBook.uniform_exact _ _ (sides_all ids all),sharedArchive]
  split <;> simp_all

theorem agreesWithClaims (f : Source files → String) (ok : joint files watch eqs js qs es cs f)
    (table : Coordinate → Option (Slot P)) (h : exactRecord (books cs) table)
    (x : Coordinate) (z : Roles P) (u : stated (books cs) x z) :
    ∃ s, table x = some s ∧ s.current = z := by
  obtain ⟨⟨j,b⟩,q,m,w,e,rfl⟩ := u
  obtain ⟨c,v,a,r,t⟩ := represents105 _ _ _ _ _ _ _ _ (ok.1 j) b q m x.unit w
  rw [e] at v r
  exact ⟨_,(h x _).mpr ⟨(j,b),c,v,a,r,rfl⟩,t⟩

theorem completeScope (f : Source files → String) (ok : joint files watch eqs js qs es cs f)
    (table : Coordinate → Option (Slot P)) (h : exactRecord (books cs) table)
    (x : Coordinate) :
    (∃ s, table x = some s) ↔ ∃ k c, includes (books cs k) x c := by
  unfold exactRecord at h
  simp only [h]
  constructor
  · rintro ⟨_,j,c,u,_⟩
    exact ⟨j,c,u⟩
  rintro ⟨⟨j,b⟩,c,u⟩
  have v : histories (books cs (j,b)).kind (books cs (j,b)).docs (books cs (j,b)).book := by
    obtain ⟨_,_,l,r,_⟩ := ok.1 j
    cases b
    · exact l
    exact r
  obtain ⟨a,r⟩ := RecordBook.available _ _ v c u
  exact ⟨_,(j,b),c,u,a,r,rfl⟩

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
