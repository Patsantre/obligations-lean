import Audit.BookOrderMixedInterAgainstPoolLiveClosing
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
variable (f : Docket P) (mode : AssignedSetoff.Reading)
def resolves (r : Relation) (z : Report P) :=
  let c := stamp (events f.batch) r
  explains f.batch mode c z ∧ ∀ q ∈ f.batch.requests,
    reconciled (closing f) z (request f.batch q mode c)

def supported (test : Report P → Bool) (r : Relation) :=
  ∃ z, resolves f mode r z ∧ test z = true

def checkBook (test : Report P → Bool) := timed (events f.batch) fun c =>
  match execute f.batch mode c with
  | none => false
  | some z => f.batch.requests.all (fun q => closeOne (closing f) z (request f.batch q mode c)) && test z

theorem check_exact (test : Report P → Bool) {r : Relation} (hr : chronological r) :
    (checkBook f mode test).run r = true ↔ supported f mode test r := by
  rw [checkBook,timed_exact hr]
  simp only [supported,resolves,← execute_exact]
  cases execute f.batch mode (stamp (events f.batch) r) <;>
    simp [and_assoc,List.all_eq_true,close_exact]

theorem unique (r : Relation) {x y : Report P} (h : resolves f mode r x) (g : resolves f mode r y) :
    x = y := Option.some.inj (((execute_exact ..).mpr h.1).symm.trans ((execute_exact ..).mpr g.1))

end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
