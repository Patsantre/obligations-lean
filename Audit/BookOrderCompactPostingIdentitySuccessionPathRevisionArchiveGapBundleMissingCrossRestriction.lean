import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossFamily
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
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable {I : Type} (cs : I → Packet P) (ids : List I) (start : I)
variable [DecidableEq (Source files)]


def subset (i : {j // j ∈ ids}) := cs i.val

def feasible := ∃ f, joint files watch eqs js qs es (subset cs ids) f

theorem restrict (f : Source files → String) (ok : joint files watch eqs js qs es cs f) :
    feasible files watch eqs js qs es cs ids := by
  obtain ⟨v,⟨ledger,law⟩,vs,a,b,h⟩ := ok
  have lift (x : Coordinate) (z : Roles P) (u : stated (books (subset cs ids)) x z) :
      ledger x = some z := by
    obtain ⟨⟨i,t⟩,q,m,w,p,e⟩ := u
    exact (law x z).mpr ⟨(i.val,t),q,m,w,p,e⟩
  obtain ⟨tab,exactTab,_⟩ := fromSingle (books (subset cs ids)) (fun x y z u w =>
    Option.some.inj ((lift x y u).symm.trans (lift x z w)))
  exact ⟨f,fun i => v i.val,⟨tab,exactTab⟩,vs,a,b,fun i => h i.val⟩

theorem ledgerFromPairs
    (tests : ∀ i j, feasible files watch eqs js qs es cs [i,j]) :
    ∃ ledger, exactLedger (books cs) ledger := by
  suffices ∀ x y z, stated (books cs) x y → stated (books cs) x z → y = z by
    obtain ⟨t,h,_⟩ := fromSingle _ this
    exact ⟨t,h⟩
  rintro x y z ⟨⟨i,b⟩,q,m,w,p,e⟩ ⟨⟨j,d⟩,r,n,u,k,g⟩
  obtain ⟨_,_,⟨ledger,h⟩,_⟩ := tests i j
  have a := (h x y).mpr ⟨(⟨i,.head _⟩,b),q,m,w,p,e⟩
  have t := (h x z).mpr ⟨(⟨j,.tail _ (.head _)⟩,d),r,n,u,k,g⟩
  exact Option.some.inj (a.symm.trans t)

theorem swapVouchers (f : Source files → String) (z : Snapshot P) (ps : List (Pair P))
    (v w : J → List (Voucher P)) (same : (fun j => answer (v j)) = fun j => answer (w j))
    (h : inHistory files f watch js z v ps) : inHistory files f watch js z w ps := by
  obtain ⟨a,⟨⟨c,u,p⟩,m⟩,t⟩ := h
  refine ⟨a,⟨⟨c,u,?_⟩,m⟩,t⟩
  rw [History.faithful_iff,← same]
  exact (History.faithful_iff ..).mp p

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
