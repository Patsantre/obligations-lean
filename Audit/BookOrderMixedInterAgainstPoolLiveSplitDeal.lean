import Audit.BookOrderMixedInterAgainstPoolLiveSplitFlow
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
structure Sale (P : Type) where
  proposal : Transfer P
  scope : ClaimTransfer.Scope
  terms : ClaimTransfer.Terms := {}

def localFile (f : Price P) (w : Sheet P) (x : Sale P) :=
  let a := x.proposal.move.fromParty
  let c := f.chain.base.claim
  {f.chain.base with claim := {c with quantity := amount a w,creditor := a}, proposal := x.proposal,scope := x.scope,terms := x.terms}

structure Change (P : Type) where
  source : P
  units : Nat
  target : Destination P

def effect (w : Sheet P) (c : Change P) := move w c.source c.units c.target

def trade (f : Price P) (w : Sheet P) (x : Sale P) : Option (Change P) := do
  let file := localFile f w x
  let s ← (file.move (ClaimTransfer.Account.opening file.claim)).toOption
  let p := x.proposal
  let a := p.move.fromParty
  let b := p.move.toParty
  if !s.finding.passes || a == b || s.holder != b then none else
  let n := s.holderBalance+s.byIdentity
  if n == 0 || n > amount a w then none else
  if s.byIdentity == 0 then return ⟨a,n,.owner b⟩
  if s.byIdentity == n && b == file.claim.debtor then
    return ⟨a,n,.extinguish .identity p.move.effective p.id⟩
  else none

def payment (f : Price P) (w : Sheet P) (t : Moment) (id : String)
    (r : ClaimTransfer.Payment P Setoff.Subject) : Option (Change P) :=
  let c := f.chain.base.claim
  if r.payer = c.debtor ∧ r.recipient ≠ r.payer ∧ r.item = c.item ∧
      0 < r.quantity ∧ 0 < amount r.recipient w then
    some ⟨r.recipient,min (amount r.recipient w) r.quantity,.extinguish .cash t id⟩
  else none

def precise (w : Sheet P) (c : Change P) :=
  0 < c.units ∧ c.units ≤ amount c.source w ∧
    match c.target with
    | .owner b => c.source ≠ b
    | .extinguish .. => True

theorem trade_precise (f : Price P) (w : Sheet P) (x : Sale P) (c : Change P)
    (h : trade f w x = some c) : precise w c := by
  let file := localFile f w x
  cases e : (file.move (ClaimTransfer.Account.opening file.claim)).toOption with
  | none => simp [trade,show localFile f w x = file from rfl,e] at h
  | some s =>
    unfold trade at h
    simp [show localFile f w x = file from rfl,e] at h
    repeat' first | split at h | contradiction
    all_goals
      cases Option.some.inj h
      simp only [not_or] at *
      simp [precise]
      repeat' first | constructor | omega | exact (‹(¬s.finding.passes = false ∧ ¬x.proposal.move.fromParty = x.proposal.move.toParty) ∧ _›).1.2
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
