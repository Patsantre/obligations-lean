import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossBound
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


def limit := max 2 ((candidatesFor files watch eqs js qs es cs start).length + 1)

theorem compact105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es) :
    (∃ f, joint files watch eqs js qs es cs f) ↔
      ∀ xs : List I, xs ≠ [] → xs.length ≤ limit files watch eqs js qs es cs start →
        feasible files watch eqs js qs es cs xs := by
  constructor
  · rintro ⟨f,h⟩ xs _ _
    exact restrict _ _ _ _ _ _ _ xs f h
  intro test
  obtain ⟨ledger,law⟩ := ledgerFromPairs files watch eqs js qs es cs
    (fun i j => test [i,j] (by simp) (Nat.le_max_left _ _))
  have small := fun (xs : List I)
      (k : xs.length ≤ (candidatesFor files watch eqs js qs es cs start).length) =>
    liftView files watch eqs js qs es cs xs start cj cq ce
      (test (start :: xs) (by simp) (Nat.le_trans (Nat.succ_le_succ k) (Nat.le_max_right _ _)))
  obtain ⟨p,_,good⟩ := boundedTest _ (fitsPacket files watch eqs js qs es cs) small
  obtain ⟨_,vs,a,b,e,_⟩ := good start
  refine ⟨p.1,fun i => (good i).1,⟨ledger,law⟩,vs,a,b,?_⟩
  intro i t
  obtain ⟨_,other,_,_,h,k⟩ := good i
  exact swapVouchers _ _ _ _ _ _ _ _ (h.trans e.symm) (k t)

theorem obstruction (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (failed : ¬∃ f, joint files watch eqs js qs es cs f) :
    ∃ xs : List I, xs ≠ [] ∧ xs.length ≤ limit files watch eqs js qs es cs start ∧
      ¬feasible files watch eqs js qs es cs xs := by
  apply Classical.byContradiction
  intro h
  apply failed
  apply (compact105 _ _ _ _ _ _ _ start cj cq ce).mpr
  intro xs ne m
  exact Classical.byContradiction fun no => h ⟨xs,ne,m,no⟩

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
