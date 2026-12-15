import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateReviewJoint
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
namespace Review
variable (f : CaseFile P) (mode : AssignedSetoff.Reading) (b : Basis) (xs : List (Item P))
  (test : Result P → Bool)

def check (c : Clock) (u : Report P) :=
  (finish f b xs c u).toOption.any test

def inspectBook : Constraint := sparse {
  reads := (Dated.inspectBook f mode (fun _ => true)).reads ++ comparisons (keys f xs)
  run := fun r => (Dated.inspectBook f mode (check f b xs test (stamp (keys f xs) r))).run r
  stable := by
    intro a d same
    have eq := localClock (keys f xs) a d (fun e k => same e (List.mem_append_of_mem_right _ k))
    simp only [eq]
    exact (Dated.inspectBook f mode (check f b xs test (stamp (keys f xs) d))).stable a d (fun e k =>
      same e (List.mem_append_of_mem_left _ k)) }

def witness (r : Relation) :=
  ∃ z, resolved f mode b xs r z ∧ test z = true ∧ supported f mode b xs r z ∧
    ∀ y, resolved f mode b xs r y → y = z

theorem inspect_exact {r : Relation} (hr : chronological r) :
    (inspectBook f mode b xs test).run r = true ↔ witness f mode b xs test r := by
  rw [inspectBook,sparse_exact _ hr]
  simp only [Dated.inspectBook,sparse_exact _ hr]
  have eq : (solve f mode r).any (check f b xs test (stamp (keys f xs) r)) =
      (evaluate f mode b xs r).toOption.any test := by
    unfold evaluate
    cases t : diagnose f mode r with
    | ok u => rw [(exact_result ..).mp t]; rfl
    | error e =>
      cases g : solve f mode r with
      | none => rfl
      | some u =>
        have h := (exact_result f mode r u).mpr g
        rw [t] at h; contradiction
  rw [eq]
  simp only [witness,← exact_eval f mode b xs hr]
  cases t : evaluate f mode b xs r with
  | error e => simp [Except.toOption,Option.any]
  | ok z =>
    have h := certificate f mode b xs hr z ((exact_eval f mode b xs hr z).mp t)
    simp [Except.toOption,Option.any,h]
end Review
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
