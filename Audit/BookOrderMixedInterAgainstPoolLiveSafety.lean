import Audit.BookOrderMixedInterAgainstPoolLiveAdmission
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
def safeLine (line : Line P) :=
  ∃ (s : Reading line.plan.a.history.price) (n : Nat), valid s ∧
    line.out.remaining (passive line.plan) line.plan.a.cut = .ok n ∧
    n = s.state.account.retained + (s.state.account.holderBalance - used line.plan line.out) ∧
    (0 < used line.plan line.out → line.plan.a.history.notice.recipient = s.state.account.holder) ∧
    ∀ u, hits u (spent s.stock) ≤ 1

variable {b : Batch P} {mode : AssignedSetoff.Reading} {c : Clock}
    {w : Carry P} {qs : List (Request P)} {z : Report P}

theorem everyLine (h : HistoryTrace b mode c w qs z) :
    ∀ line ∈ z.lines, safeLine line := by
  induction h with
  | nil => simp
  | @step w q _ s l last ls prep _ ok _ ih =>
    intro line m
    cases List.mem_cons.mp m with
    | inr later => exact ih line later
    | inl eq =>
      subst line
      have v := (prepared _ _ _ prep).2.2.1
      obtain ⟨n,r,e,addr⟩ := protectedBalance s w l ok
      exact ⟨s.cursor,n,v,r,e,addr,fun u => (noReuse _ v u).1⟩

def safeClosing (a : Case P) (t : Moment) (z : Report P) :=
  ∃ s, atClose t z a = some s ∧ residual t z a s = .ok s.state.account.remaining ∧
    s.state.account.remaining + sum a.history.notice.passive.target z +
      marked .cash s.stock + marked .identity s.stock = a.history.price.chain.base.claim.quantity ∧
    ∀ u, multiplicity s.stock u = if u < a.history.price.chain.base.claim.quantity then 1 else 0

theorem safety {f : Docket P} {r : Relation} (h : resolves f mode r z) :
    PairedRecords (baseBook f.batch).records z.final.core.rows z.final.core.entries ∧
    (∀ line ∈ z.lines, safeLine line) ∧
    ∀ q ∈ f.batch.requests,
      safeClosing (request f.batch q mode (stamp (events f.batch) r)) (closing f) z := by
  refine ⟨pairs h.1,everyLine h.1.2.2.1,?_⟩
  intro q m
  obtain ⟨s,hs,v,e,eq⟩ := outstanding _ _ _ (h.2 q m)
  exact ⟨s,hs,e,eq,v.2⟩
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
