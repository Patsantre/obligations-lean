import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundEntries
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
structure Base (P : Type) where
  origin : Case P
  cursor : Reading origin.history.price

structure Page (P : Type) where
  record : Record P
  core : State P
  lines : List (Live.Line P) := []

def envelope (ps : Parts) : Option Portion :=
  ps.foldl (fun acc p => if p.lo < p.hi then
    some (match acc with
      | none => p
      | some x => ⟨min x.lo p.lo,max x.hi p.hi⟩) else acc) none

def statement (b : Base P) (q : Request P) (t : Moment) : Case P :=
  let a := b.origin
  ⟨{a.history with notice := q.notice,basis := q.basis},t,t,(a.reading.1,q.early)⟩

def duty (a : Case P) (w : Sheet P) :=
  let f := a.history.price
  let ref := (f.line a.cut []).case.schedule.ref
  f.line a.cut (w.past.enum.filterMap fun (i,m) =>
    if m.reason == .offset then none else
    some ⟨ref,"live/" ++ toString i ++ "/" ++ m.id,m.date,m.part,
      if m.reason == .cash then .performance else .otherDischarge,.decided true m.date⟩)

open ClaimTransfer.Defences
def scope (b : Base P) (a : Case P) (w : Sheet P) : Option (Option (Params P)) := do
  let some g := grant b.cursor | none
  let n := a.history.notice
  let some span := envelope (owned n.recipient w.lots) | return none
  let f := a.history.price
  let claim := f.chain.base.claim
  if n.recipient == claim.creditor then none else
  if !a.history.basis.established || n.declarant != claim.debtor ||
      n.active.target.debtor != claim.creditor || n.active.target.creditor != claim.debtor ||
      n.limit == some 0 then return none
  let counter ← (a.history.other.findDuty n.active.target).toOption
  if counter.case.schedule.opens.before a.history.basis.arisen then none else
  if a.cut.before counter.case.schedule.opens then return none
  let asked ← (counter.range n.active.extent).toOption
  let range ← ((duty a w).range n.passive.extent).toOption
  let arrivals' ← (arrivals f.chain (b.cursor.state.stages.filter (·.finding.passes))
    {awareness := a.history.awareness} a.cut).toOption
  let assigned := AssignedSetoff.intersect span (AssignedSetoff.intersect g range)
  return some ⟨n.recipient,asked,assigned,counter,a.history.basis.arisen,
    ⟨earliestTime (arrivals'.filter Arrival.certain),earliestTime arrivals'⟩⟩

def prepare (b : Base P) (w : Page P) (q : Request P) : Option (Live.Plan P) := do
  let t ← q.notice.delivered
  let a := statement b q t
  if eligible a ∧ w.record.through.before t = true ∧ q.notice.id ∉ w.record.seen then
    let opt ← scope b a w.record.sheet
    return ⟨a,(),duty a w.record.sheet,opt⟩
  else none
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
