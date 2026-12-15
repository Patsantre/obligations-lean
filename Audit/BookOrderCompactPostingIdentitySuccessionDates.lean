import Audit.BookOrderCompactPostingIdentitySuccessionBalance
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

variable (c : ClaimTransfer.Principal P)
def instants :=
  let f := c.chain.base
  f.proposal.move.effective ::
    ((c.chain.subsequent.filter (fun a => a.proposal.move.right == f.claim.id)).map
      (fun a => a.proposal.move.effective) ++
     (f.payments.filter (fun r => r.right == f.claim.id)).map (fun r => r.time))

theorem paymentDate (r : ClaimTransfer.Entry String (ClaimTransfer.Posting String P Setoff.Subject))
    (h : r ∈ c.chain.base.payments) (e : r.right = c.chain.base.claim.id) :
    r.time ∈ instants c := by
  exact List.Mem.tail _ (List.mem_append_of_mem_right _
    (List.mem_map_of_mem _ (List.mem_filter.mpr ⟨h,(beq_iff_eq _ _).mpr e⟩)))

theorem laterDate (a : ClaimTransfer.NextTransfer String P) (h : a ∈ c.chain.subsequent)
    (e : a.proposal.move.right = c.chain.base.claim.id) :
    a.proposal.move.effective ∈ instants c := by
  apply List.Mem.tail
  apply List.mem_append_of_mem_left
  exact List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨h,by simp [e]⟩,rfl⟩

variable (reg : Register P) (q : Demand P)
def dates :=
  match reg (address q) with
  | some (.creditor p) => (instants p).filter fun t =>
      p.chain.base.includesMove t && !q.span.cut.before t
  | some (.sequence f) => (Path.visible q.span.cut f).map Path.date
  | _ => []

def atCut (t : Moment) := {q with span := {q.span with cut := t}}

def checkpoints (qs : List (Demand P)) :=
  qs.bind fun x => (distinct (x.span.cut :: dates reg x)).map (atCut x)

theorem included (qs : List (Demand P)) (h : q ∈ qs) (t : Moment)
    (k : t = q.span.cut ∨ t ∈ dates reg q) : atCut q t ∈ checkpoints reg qs := by
  exact (Consistency.Composition.member_bind ..).mpr ⟨_,h,
    List.mem_map_of_mem _ ((mem_distinct ..).mpr (List.mem_cons.mpr k))⟩

theorem onDate (qs : List (Demand P)) (h : q ∈ qs) (t : Moment)
    (a : reg (address q) = some (.creditor c)) (k : t ∈ instants c)
    (e : c.chain.base.includesMove t = true) (b : q.span.cut.before t = false) :
    atCut q t ∈ checkpoints reg qs :=
  included reg q qs h t (.inr (by simp [dates,a,List.mem_filter,k,e,b]))

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
