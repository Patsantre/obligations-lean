import Audit.BookOrderMixedInterAgainstSupport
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
open Titles.Former (Letter Proof arrival confirmation returnDate proofKey)
abbrev Transfer (P : Type) := ClaimTransfer.Proposal String P
abbrev Next (P : Type) := ClaimTransfer.NextTransfer String P
abbrev PaymentRow (P : Type) := ClaimTransfer.Entry String (ClaimTransfer.Posting String P Setoff.Subject)
abbrev Source (P : Type) := ClaimTransfer.Claim String P Setoff.Subject

structure File (P : Type) where
  claim : Source P
  contract : String
  dueDay : Nat
  opening : Moment
  complete : Moment
  first : Nat × Transfer P
  more : List (Nat × Next P) := []
  terms : ClaimTransfer.Terms := {}
  scope : ClaimTransfer.Scope := {}
  cash : List (Nat × PaymentRow P) := []
  letters : List (Nat × Letter P) := []
  proofs : List (Nat × Proof P) := []
  statement : Setoff.Notice P
  other : Ledger P
  basis : AssignedSetoff.Basis P
  early : AssignedSetoff.EarlyScope := .unresolved

def move (n : Nat) (p : Transfer P) := original (assignment p.move.effective n)
def money (x : Nat × PaymentRow P) := extra x.2.time 1 x.1
def dates (n : Nat) (l : Letter P) :=
  (Titles.Former.delivered (n,l)).toList ++ (l.confirmed.map (confirmation n)).toList ++
    (l.mayPayOldAgain.map (returnDate n)).toList

variable (f : File P)
def service := delivery f.statement.id (f.statement.delivered.getD ⟨0,0⟩)
def keys : List Event :=
  service f :: move f.first.1 f.first.2 ::
    (f.more.map fun x => move x.1 x.2.proposal) ++ f.cash.map money ++
    (f.letters.bind fun x => dates x.1 x.2) ++ f.proofs.map proofKey

def reliable :=
  f.statement.delivered.isSome && f.terms.edition == .book2016 &&
  f.more.all (fun x => (x.2.terms.getD f.terms).edition == .book2016) &&
  Titles.Former.fresh Prod.fst (f.first :: f.more.map fun x => (x.1,x.2.proposal)) &&
  Titles.Former.fresh Prod.fst f.cash && Titles.Former.fresh Prod.fst f.letters &&
  Titles.Former.fresh Prod.fst f.proofs

def proposal (c : Clock) (n : Nat) (p : Transfer P) : Transfer P :=
  {p with move := {p.move with effective := c (move n p)},
          consent := p.consent.map fun e => {e with effective := pad (keys f) e.effective}}

def readLetter (c : Clock) (x : Nat × Letter P) : Letter P :=
  {x.2 with
    sent := pad (keys f) x.2.sent
    confirmed := x.2.confirmed.map (c ∘ confirmation x.1)
    mayPayOldAgain := x.2.mayPayOldAgain.map (c ∘ returnDate x.1)
    delivery := match x.2.delivery with
      | .received t => .received (c (arrival x.1 t))
      | .deemed t => .deemed (c (arrival x.1 t))
      | d => d}

def endOf (es : List Event) (t : Moment) : Moment :=
  ⟨t.day,(pad es t).withinDay + es.length + 1⟩

def source (c : Clock) : ClaimTransfer.File String P Setoff.Subject where
  claim := f.claim
  opening := pad (keys f) f.opening
  completeThrough := endOf (keys f) f.complete
  proposal := proposal f c f.first.1 f.first.2
  terms := f.terms
  scope := f.scope
  payments := f.cash.map fun x => {x.2 with time := c (money x)}
  notices := f.letters.map (readLetter f c)
  proofs := f.proofs.map fun x => {x.2 with received := c (proofKey x)}

def price (c : Clock) : ClaimTransfer.Principal P where
  contract := f.contract
  dueDay := f.dueDay
  chain := {base := source f c,subsequent := f.more.map fun x =>
    {x.2 with proposal := proposal f c x.1 x.2.proposal}}

def input (mode : AssignedSetoff.Reading) (c : Clock) : AssignedBar.Input P Setoff.Subject :=
  let t := c (service f)
  let n := {f.statement with orderInDay := t.withinDay}
  ⟨⟨(price f c).denominated,f.other,f.basis,n,[]⟩,t,t,(mode,f.early)⟩
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
