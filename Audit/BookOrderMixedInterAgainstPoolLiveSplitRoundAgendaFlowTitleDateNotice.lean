import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateSchedule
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
abbrev Advice (P : Type) := ClaimTransfer.Review String P

def advance (f : CaseFile P) (c : Clock) (cut : Moment) (xs : List (Advice P))
    (s : Sale P) : Option (List (Advice P)) := do
  let ns := (f.letters.filter (fun m => decide (m.key = s.deed.key))).map (mail c)
  let answers ← (ClaimTransfer.noticeResults ns (proposal c s) cut).toOption
  return (xs.bind fun a => answers.map fun n =>
    a.read ⟨s.deed.id,s.deed.buyer,n.state != .absent,true,n.state == .effective,n.elapsed⟩).eraseDups

def advice (f : CaseFile P) (c : Clock) (cut : Moment) (k : Key P)
    (path : List (Sale P)) : Option (List (Advice P)) :=
  path.foldlM (advance f c cut) [{advice := {notifiedPayee := original k}}]

def protects (f : CaseFile P) (c : Clock) (cut : Moment) (k : Key P)
    (path : List (Sale P)) (holder actual : P) : Option Bool := do
  if actual = holder then return true
  let xs ← advice f c cut k path
  (ClaimTransfer.consistentNotice (xs.map (fun x =>
    x.advice.notifiedPayee == actual || x.advice.mayAlsoPay == some actual))).toOption

theorem direct (f : CaseFile P) (c : Clock) (cut : Moment) (k : Key P)
    (path : List (Sale P)) (p : P) : protects f c cut k path p p = some true := by
  simp [protects]

structure Portion (P : Type) where
  holder : P
  path : List (Sale P)
  units : Nat

abbrev LotKey (P : Type) := Key P × Option String
abbrev Inventory (P : Type) := LotKey P → Option (Portion P)

def replaceAt (w : Inventory P) (k : LotKey P) (a : Portion P) : Inventory P :=
  fun i => if i = k then some a else w i

def left (w : Inventory P) (k : LotKey P) := ((w k).map Portion.units).getD 0

def split (w : Inventory P) (s : Sale P) : Option (Inventory P) := do
  let d := s.deed
  let k := (d.key,s.parent)
  let j := (d.key,some d.id)
  let a ← w k
  if (w j).isSome || d.seller != a.holder || d.units == 0 || a.units < d.units then none
  else return replaceAt (replaceAt w k {a with units := a.units - d.units}) j ⟨d.buyer,a.path ++ [s],d.units⟩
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
