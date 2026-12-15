import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossGrid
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
theorem sameVisible (a b : Moment) (xs : List (Deed P))
    (h : ∀ d ∈ xs, a.before (date d) = b.before (date d)) :
    xs.filter (active a) = xs.filter (active b) := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    rw [List.filter_cons,List.filter_cons,ih (fun t m => h t (.tail _ m))]
    simp only [active,h d (.head _)]

theorem samePart (i j : Nat) (c : Card P) (seen : Moment) (ch : ClaimTransfer.Character)
    (a b : Layout P) (ds : List (Deed P))
    (h : Valid c seen ch a ds b) (init : a i = a j)
    (same : ∀ d ∈ ds, inside (scope d) i ↔ inside (scope d) j) : b i = b j := by
  induction h with
  | done => exact init
  | @step a _ d ds s p _ _ ih =>
    apply ih _ (fun t m => same t (.tail _ m))
    rw [write,write,(recorded _ _ _ _ p).2]
    by_cases k : inside (scope d) i
    · rw [if_pos k,if_pos ((same d (.head _)).mp k)]
    rw [if_neg k,if_neg (mt (same d (.head _)).mpr k),init]

variable {I : Type} (ed : I → Edition P) (ids : List I) (x : Coordinate)

theorem reducePoint (all : ∀ i, i ∈ ids) (keyUsed : x.debt ∈ keys ed ids) :
    ∃ y ∈ grid ed ids, ∀ s, emitted ed x s → emitted ed y s := by
  obtain ⟨t,tick,le,cut⟩ := floorTime x.cut (dates ed ids)
  obtain ⟨i,edge,lim,pos⟩ := floorUnit x.unit (edges ed ids)
  refine ⟨⟨x.debt,t,i⟩,(Consistency.Composition.member_bind ..).mpr
    ⟨_,keyUsed,(Consistency.Composition.member_bind ..).mpr ⟨_,tick,List.mem_map_of_mem _ edge⟩⟩,?_⟩
  rintro s ⟨j,c,⟨m,size,time⟩,a,h,rfl⟩
  refine ⟨j,c,⟨m,Nat.lt_of_le_of_lt lim size,transTime le time⟩,a,?_,?_⟩
  · have eq := sameVisible t x.cut (sort (groupFor (ed j).kind (ed j).docs c).deeds) (by
      intro d u
      rw [mem_sort,grouped] at u
      exact cut _ ((Consistency.Composition.member_bind ..).mpr
        ⟨j,all j,List.mem_map_of_mem date u.1⟩))
    change replay _ _ _ _ (List.filter (active t) (sort (groupFor (ed j).kind (ed j).docs c).deeds)) = _
    rw [eq]
    exact h
  · unfold value replayAt at h
    apply samePart i x.unit _ _ _ _ _ _ ((replay_exact ..).mp h) rfl
    intro d u
    simp only [visible,chronological,List.mem_filter,mem_sort,grouped] at u
    have mem (n : Nat) (v : n ∈ [(scope d).lo,(scope d).hi]) : n ∈ edges ed ids :=
      (Consistency.Composition.member_bind ..).mpr
        ⟨j,all j,(Consistency.Composition.member_bind ..).mpr ⟨d,u.1.1,v⟩⟩
    have lo := pos _ (mem _ (.head _))
    have hi := pos _ (mem _ (.tail _ (.head _)))
    unfold inside
    omega
end RecordBook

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
