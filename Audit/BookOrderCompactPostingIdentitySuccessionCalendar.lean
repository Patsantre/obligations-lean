import Audit.BookOrderCompactPostingIdentitySuccessionTimeline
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

def recorded (z : Snapshot P) (d : DebtId) :=
  let b := z.input.book
  ((b.duties.filter fun x => code x.target == d).bind fun x =>
    x.case.schedule.paid.map (·.when) ++ x.case.ends.map (·.when) ++
      x.case.interruptions.bind (fun e => e.starts :: e.resumes.toList)) ++
    ((b.records ++ z.records).filter (fun x => code x.target == d)).map (·.when)

variable (reg : Register P) (old new : Snapshot P)
def calendar (qs : List (Demand P)) :=
  qs.bind fun q =>
    let ds := match reg (address q) with
      | some (.creditor c) =>
        (recorded old (address q) ++ recorded new (address q)).filter fun t =>
          !t.before c.chain.base.opening && !q.span.cut.before t
      | _ => []
    (distinct (q.span.cut :: (dates reg q ++ ds))).map (atCut q)

theorem includesAll (qs : List (Demand P)) (x : Demand P)
    (h : x ∈ checkpoints reg qs) : x ∈ calendar reg old new qs := by
  obtain ⟨q,m,u⟩ := (Consistency.Composition.member_bind ..).mp h
  obtain ⟨t,k,rfl⟩ := List.mem_map.mp u
  refine (Consistency.Composition.member_bind ..).mpr ⟨q,m,List.mem_map.mpr ⟨t,?_,rfl⟩⟩
  apply (mem_distinct ..).mpr
  rcases List.mem_cons.mp ((mem_distinct ..).mp k) with rfl|e
  · exact .head _
  exact .tail _ (List.mem_append_of_mem_left _ e)

theorem includesRecord (qs : List (Demand P)) (q : Demand P) (m : q ∈ qs)
    (c : ClaimTransfer.Principal P) (h : reg (address q) = some (.creditor c))
    (t : Moment) (l : t.before c.chain.base.opening = false) (u : q.span.cut.before t = false)
    (k : t ∈ recorded old (address q) ++ recorded new (address q)) :
    atCut q t ∈ calendar reg old new qs := by
  refine (Consistency.Composition.member_bind ..).mpr ⟨q,m,List.mem_map.mpr ⟨t,?_,rfl⟩⟩
  simp only [h]
  exact (mem_distinct ..).mpr (.tail _ (List.mem_append_of_mem_right _
    (List.mem_filter.mpr ⟨k,by simp [l,u]⟩)))

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
