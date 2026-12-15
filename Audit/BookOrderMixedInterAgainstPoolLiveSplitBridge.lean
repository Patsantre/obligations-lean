import Audit.BookOrderMixedInterAgainstPoolLiveSplitBalances
import Audit.BookOrderMixedInterAgainstPoolLiveSafety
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
def seed (f : Price P) (t : Moment) (z : Reading f) (ids : List String) : Record P :=
  ⟨fromCursor f.chain.base.claim.creditor z,t,
    ids ++ z.state.stages.map (·.proposal.id) ++ f.chain.base.payments.map (·.id),[]⟩

def ready (f : Price P) (t : Moment) (xs : List (Entry P)) :=
  !t.before f.chain.base.proposal.move.effective &&
  f.chain.subsequent.all (fun e => !t.before e.proposal.move.effective) &&
  f.chain.base.payments.all (fun r => !t.before r.time) &&
  xs.all (fun e => match e with
    | .sell x => x.terms.edition == .book2016
    | .pay _ _ r => !r.representsHolder)

variable (t : Moment) (z : Live.Report P) (a : Case P) (xs : List (Entry P))
def initial (s : Reading a.history.price) :=
  seed a.history.price t s (z.lines.map (·.plan.a.history.notice.id))

def resume : Option (Record P) := do
  if closeOne t z a && ready a.history.price t xs then
    let s ← atClose t z a
    run a.history.price (initial t z a s) xs
  else none

def follows (y : Record P) :=
  reconciled t z a ∧ ready a.history.price t xs = true ∧
  ∃ s, atClose t z a = some s ∧ Trace a.history.price (initial t z a s) xs y

theorem resume_exact (y : Record P) : resume t z a xs = some y ↔ follows t z a xs y := by
  cases h : closeOne t z a <;> cases g : ready a.history.price t xs <;>
    cases e : atClose t z a <;> simp [resume,follows,← close_exact,h,g,e,exactRun]

theorem safety (y : Record P) (h : follows t z a xs y) :
    sound a.history.price.chain.base.claim.quantity y.sheet ∧
    (∀ e ∈ y.log, explained a.history.price e) ∧
    ∀ b c : P, b ≠ c → ∀ u, hits u (owned b y.sheet.lots) + hits u (owned c y.sheet.lots) +
      hits u (y.sheet.past.map Mark.part) ≤ 1 := by
  obtain ⟨_,_,s,hs,tr⟩ := h
  have v := replay_valid _ _ _ _ ((evaluate_exact ..).mp hs)
  have ok := conserved _ tr (inherited a.history.price.chain.base.claim.creditor s v)
  exact ⟨ok,postings _ tr (by simp [initial,seed]),uniqueUnits _ ok⟩

def branch (k : Target P) (xs : List (Entry P)) (z : Live.Report P) : Option (Record P) := do
  let l ← z.lines.find? fun l => passive l.plan == k
  resume t z l.plan.a xs

def view (k : Target P) (xs : List (Entry P)) (z : Live.Report P) (p : P) :=
  (branch t k xs z).map (fun r => amount p r.sheet)
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
