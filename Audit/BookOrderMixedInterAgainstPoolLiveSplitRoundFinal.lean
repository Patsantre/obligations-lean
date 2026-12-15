import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundConservation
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
theorem opening (t : Moment) (z : Live.Report P) (a : Case P) (s : Reading a.history.price)
    (v : valid s) : gross (beginAt t z a s) = s.state.account.remaining := by
  obtain ⟨⟨held,kept,_,_⟩,_⟩ := v
  have room := s.state.account.withinRemaining
  simp [gross,openAmount,mergers,credits,offsets,beginAt,initial,seed,fromCursor,flatten,
    sizeAppend,BatchPayments.sum,held,kept,ClaimTransfer.Account.holderBalance]
  omega

variable (f : Docket P) (x : Script P) (z : Live.Report P) (w : Journal P)
def settled :=
  PairedRecords (baseBook f.batch).records w.page.core.rows w.page.core.entries ∧
  BatchPayments.sum Receipt.tender w.receipts = credits w +
    BatchPayments.sum Receipt.misdirected w.receipts + BatchPayments.sum Receipt.excess w.receipts ∧
  ∃ l, z.lines.find? (fun l => passive l.plan == x.target) = some l ∧
    sound l.plan.a.history.price.chain.base.claim.quantity w.page.record.sheet ∧
    ∃ s, atClose (closing f) z l.plan.a = some s ∧
      openAmount w + mergers w + credits w + offsets w +
        Live.sum (passive l.plan) z + marked .cash s.stock + marked .identity s.stock =
        l.plan.a.history.price.chain.base.claim.quantity

theorem conservation {mode : AssignedSetoff.Reading} {r : Relation}
    (h : resolves f mode r z) (run' : launch f x z = some w) : settled f x z w := by
  obtain ⟨l,line,c,_,_,s,hs,run,ok⟩ := (launch_exact _ _ _ _ h).mp run'
  obtain ⟨y,e,v,_,eq⟩ := outstanding _ _ _ c
  cases Option.some.inj (e.symm.trans hs)
  refine ⟨ok.2.1,receipt_total _ ok.2.2,l,line,ok.1,_,e,?_⟩
  have g := total ⟨l.plan.a,s⟩ x.letters (beginAt (closing f) z l.plan.a s) w x.actions
    (rows := (baseBook f.batch).records)
    ⟨inherited l.plan.a.history.price.chain.base.claim.creditor s v,pairs h.1,by simp [beginAt]⟩ run
  rw [opening _ _ _ _ v] at g
  change gross w + _ + _ + _ = _
  rw [g]
  exact eq
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
