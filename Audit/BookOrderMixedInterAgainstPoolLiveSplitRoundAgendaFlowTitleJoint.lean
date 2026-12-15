import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleSolve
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
variable (f : Flow.File P) (mode : AssignedSetoff.Reading) (plan : List (Instruction P))

def soundRun (r : Relation) (w : Register P) :=
  let a := script (stamp (keys f) r) f
  certified f mode r w.core ∧
  ∃ u, Live.resolves f.docket mode r u ∧
    ∃ l, u.lines.find? (fun l => passive l.plan == a.target) = some l ∧
    ∃ s, atClose (closing f.docket) u l.plan.a = some s ∧
    ∃ xs, weave plan a.actions = some xs ∧
    let b : Base P := ⟨l.plan.a,s⟩
    let w₀ := init (initialState (closing f.docket) u l.plan.a s)
    ∀ left right, xs = left ++ right →
      ∃ y, run b f.evidence a.letters w₀ left = some y ∧
        run b f.evidence a.letters y right = some w ∧
        safe b f.evidence (baseBook f.docket.batch).records y.core ∧
        principal y.core = principal w₀.core ∧ reconciles b f.evidence y ∧
        ∀ z, run b f.evidence a.letters w₀ left = some z → z = y

theorem certifies {r : Relation} (hr : chronological r) (w : Register P)
    (h : accepted f mode plan r w) : soundRun f mode plan r w := by
  obtain ⟨q,u,g,l,t,s,e,xs,j,k⟩ := h
  have good := replay_valid _ _ _ _ ((evaluate_exact ..).mp e)
  have ok := start_safe f.docket f.evidence u g l.plan.a s good
  refine ⟨certificate f mode hr _ ((exactSolve f mode hr _).mpr q),u,g,l,t,s,e,xs,j,?_⟩
  dsimp only
  intro left right eq
  subst xs
  exact prefix_safe _ _ _ _ _ left right ok ⟨initial _,rfl,rfl⟩ k

variable (test : Register P → Bool)
def inspectBook : Constraint := sparse {
  reads := comparisons (events f.docket.batch) ++ comparisons (keys f)
  run := fun r => (solve f mode plan r).any test
  stable := by
    intro a b same
    have old := localClock (events f.docket.batch) a b (fun e k => same e (List.mem_append_of_mem_left _ k))
    have new := localClock (keys f) a b (fun e k => same e (List.mem_append_of_mem_right _ k))
    simp only [solve,old,new] }

def witness (r : Relation) :=
  ∃ w, accepted f mode plan r w ∧ test w = true ∧ soundRun f mode plan r w ∧
    ∀ y, accepted f mode plan r y → y = w

theorem inspect_exact {r : Relation} (hr : chronological r) :
    (inspectBook f mode plan test).run r = true ↔ witness f mode plan test r := by
  rw [inspectBook,sparse_exact _ hr]
  simp only [witness,← solved f mode plan hr]
  cases t : solve f mode plan r with
  | none => simp [Option.any]
  | some z =>
    have h := certifies f mode plan hr z ((solved f mode plan hr z).mp t)
    simp [Option.any,h]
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
