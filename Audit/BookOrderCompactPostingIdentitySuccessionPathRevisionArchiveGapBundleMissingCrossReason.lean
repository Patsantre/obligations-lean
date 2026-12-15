import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossPrefix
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
variable (kind : DebtId → ClaimTransfer.Character) (earlier later : Moment)
    (q p : Demand P) (who : Side) (i : Nat)

theorem between (docs : List (Deed P)) (c e : Card P)
    (id : code c.target = address q) (eq : c.target = e.target)
    (a b : Layout P)
    (ha : possible q.span.cut earlier (groupFor kind docs c) a)
    (hb : possible p.span.cut later (groupFor kind docs e) b)
    (le : p.span.cut.before q.span.cut = false)
    (x : (a i).current = q.roles) (y : (b i).current = p.roles)
    (ne : ¬agreesAt who q.roles p.roles) :
    ∃ d ∈ docs, relevant kind later q p who i d := by
  let deeds := (groupFor kind docs c).deeds
  have l := ((run_exact ..).mp ((recover ..).mpr ha)).2
  have r := ((run_exact ..).mp ((recover ..).mpr hb)).2
  change Valid c earlier (kind (code c.target)) (initial c)
    ((sort deeds).filter (active q.span.cut)) a at l
  have de : (groupFor kind docs e).deeds = deeds := by simp [deeds,groupFor,eq]
  change Valid e later (kind (code e.target)) (initial e)
    ((sort (groupFor kind docs e).deeds).filter (active p.span.cut)) b at r
  rw [id] at l
  rw [de,← eq,id,splitDates _ _ le _ (ordered_sort _),divide] at r
  obtain ⟨mid,pre,post⟩ := r
  have same : (a i).current = (mid i).current := by
    apply prefixAgreement _ _ _ _ _ _ _ _ _ _ _ l pre
    simp only [initial,eq]
  have diff : ¬agreesAt who (mid i).current (b i).current := by
    rw [← same,x,y]
    exact ne
  obtain ⟨d,m,t,u,s,h,w⟩ := cause _ _ _ _ _ _ post who i diff
  simp only [List.mem_filter,mem_sort,during,Bool.and_eq_true,active,Bool.not_eq_true'] at m
  obtain ⟨k,g⟩ := (grouped kind docs d c).mp m.1
  rw [y] at w
  exact ⟨d,k,g.trans id,t,m.2.1,m.2.2,u,s,h,w⟩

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
