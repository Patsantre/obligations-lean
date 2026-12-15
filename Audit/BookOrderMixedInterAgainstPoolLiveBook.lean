import Audit.BookOrderMixedInterAgainstPoolLiveTape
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
abbrev Plan (P : Type) := PlanData P Unit
abbrev Line (P : Type) := LineData P Unit

structure Carry (P : Type) where
  core : State P
  prior : Target P → List Reduction

def push (p : Plan P) (w : Carry P) (l : Setoff.Result P) : Carry P :=
  ⟨Pool.push p w.core l,fun k => if k = passive p then
    (l.entries.map fun m => Reduction.mk m.declaration p.a.cut m.passivePart) ++ w.prior k
    else w.prior k⟩

def duty (f : Price P) (t : Moment) (z : Reading f) :=
  let ref := (f.line t []).case.schedule.ref
  f.line t (z.stock.spent.enum.filterMap fun (i,m) =>
    if m.reason == .offset then none else
    some ⟨ref,"live/" ++ toString i ++ "/" ++ m.id,m.date,m.part,
      if m.reason == .cash then .performance else .otherDischarge,.decided true m.date⟩)

def grant {n : Nat} (z : Cursor P n) : Option Portion := do
  let first ← z.state.stages.head?
  if !first.finding.passes then none else
  let lo := size ((z.stock.spent.filter fun m => m.date.before first.proposal.move.effective).map Mark.part)
  return ⟨lo,lo+first.quantity⟩

open ClaimTransfer.Defences
def params (a : Case P) (z : Reading a.history.price) : Option (Option (Params P)) := do
  let f := a.history.price
  let some g := grant z | return none
  let n := a.history.notice
  let acct := z.state.account
  let claim := f.chain.base.claim
  if n.recipient != acct.holder || !a.history.basis.established || n.declarant != claim.debtor ||
      n.active.target.debtor != claim.creditor || n.active.target.creditor != claim.debtor ||
      n.limit == some 0 || acct.holderBalance == 0 then return none
  let counter ← (a.history.other.findDuty n.active.target).toOption
  if counter.case.schedule.opens.before a.history.basis.arisen then none else
  if a.cut.before counter.case.schedule.opens then return none
  let asked ← (counter.range n.active.extent).toOption
  let range ← ((duty f a.cut z).range n.passive.extent).toOption
  let stamps ← (arrivals f.chain (z.state.stages.filter (·.finding.passes))
    {awareness := a.history.awareness} a.cut).toOption
  return some ⟨acct.holder,asked,AssignedSetoff.intersect g range,counter,a.history.basis.arisen,
    ⟨earliestTime (stamps.filter Arrival.certain),earliestTime stamps⟩⟩

structure Step (P : Type) where
  plan : Plan P
  cursor : Reading plan.a.history.price

def eligible (a : Case P) :=
  AssignedBar.delivered a ∧
  AssessmentReady.compatible a.history.price a.history.other a.history.basis a.history.notice

instance (a : Case P) : Decidable (eligible a) := by
  unfold eligible AssignedBar.delivered AssessmentReady.compatible
  infer_instance

def current (a : Case P) (w : Carry P) (z : Reading a.history.price) :=
  let d := duty a.history.price a.cut z
  let b := {AssignedExecution.book a d with records := w.core.rows}
  (Setoff.evaluate (sourceBook b [a.history.notice.id]) [] a.cut).toOption.isSome

def prepare (a : Case P) (w : Carry P) : Option (Step P) := do
  if eligible a then
  let z ← evaluate a.history.price a.cut (w.prior a.history.notice.passive.target)
  if current a w z then
  let opt ← params a z
  return ⟨⟨a,(),duty a.history.price a.cut z,opt⟩,z⟩
  else none
  else none
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
