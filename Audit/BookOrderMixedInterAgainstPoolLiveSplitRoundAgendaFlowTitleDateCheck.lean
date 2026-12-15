import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateBalance
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay
namespace Against
namespace Pool
namespace Live
open Subsidiary (Portion)
namespace Split
namespace Round
namespace Agenda
namespace Funds
namespace Flow
namespace Title
namespace Dated
theorem subset (f : CaseFile P) (w : Journal P) (x : Tag)
    (h : x ∈ Flow.keys (filtered f w)) : x ∈ keys f := by
  apply List.mem_append_of_mem_left
  have union (xs ys : List Tag) : x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys := by
    induction xs with
    | nil => exact Or.inr
    | cons a xs ih =>
      simp only [List.cons_append,List.mem_cons]
      exact fun k => k.elim (fun e => .inl (.inl e)) (fun e => (ih e).imp_left Or.inr)
  rcases union _ _ h with m|m
  · obtain ⟨i,t,rfl⟩ := List.mem_map.mp m
    exact List.mem_append_of_mem_left _ (List.mem_map_of_mem Flow.tag (List.mem_filter.mp t).1)
  exact List.mem_append_of_mem_right _ m

theorem subreads (f : CaseFile P) (w : Journal P) (e : Tag × Tag)
    (h : e ∈ comparisons (Flow.keys (filtered f w))) : e ∈ comparisons (keys f) := by
  obtain ⟨x,m,t⟩ := (Composition.member_bind ..).mp h
  obtain ⟨y,g,rfl⟩ := List.mem_map.mp t
  exact (Composition.member_bind ..).mpr ⟨x,subset _ _ _ m,List.mem_map_of_mem (fun z => (x,z)) (subset _ _ _ g)⟩

variable (f : CaseFile P) (mode : AssignedSetoff.Reading) (test : Report P → Bool)
def inspectBook : Constraint := sparse {
  reads := comparisons (events f.base.docket.batch) ++ comparisons (keys f)
  run := fun r => (solve f mode r).any test
  stable := by
    intro a b same
    have old := localClock (events f.base.docket.batch) a b (fun e k => same e (List.mem_append_of_mem_left _ k))
    have full := localClock (keys f) a b (fun e k => same e (List.mem_append_of_mem_right _ k))
    have eq (w : Journal P) : settle f mode w a = settle f mode w b := by
      have sub := localClock (Flow.keys (filtered f w)) a b (fun e k =>
        same e (List.mem_append_of_mem_right _ (subreads f w e k)))
      have d : stamp (events (filtered f w).docket.batch) a =
          stamp (events (filtered f w).docket.batch) b := old
      simp only [settle,Title.solve,sub,d]
    simp only [solve,full,eq] }

def witness (r : Relation) :=
  ∃ w, accepted f mode r w ∧ test w = true ∧ balanced f mode r w ∧
    ∀ y, accepted f mode r y → y = w

theorem inspect_exact {r : Relation} (hr : chronological r) :
    (inspectBook f mode test).run r = true ↔ witness f mode test r := by
  rw [inspectBook,sparse_exact _ hr]
  simp only [witness,← solved f mode hr]
  cases t : solve f mode r with
  | none => simp [Option.any]
  | some z =>
    have h := certificate f mode hr z ((solved f mode hr z).mp t)
    simp [Option.any,h]
end Dated
end Title
end Flow
end Funds
end Agenda
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
