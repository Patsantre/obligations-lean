import Audit.BookOrderMixedInterAgainstPoolJournal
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
open Titles.Former (Letter Proof arrival confirmation returnDate proofKey)
structure Request (P : Type) where
  notice : Setoff.Notice P
  basis : AssignedSetoff.Basis P
  early : AssignedSetoff.EarlyScope := .unresolved

structure Batch (P : Type) where
  counter : Ledger P
  register : Target P → File P
  requests : List (Request P)

variable (b : Batch P) (q : Request P)
def file := {b.register q.notice.passive.target with
  statement := q.notice,other := b.counter,basis := q.basis,early := q.early}
def events := (b.requests.bind fun x => keys (file b x)).eraseDups
def ids := b.requests.map fun x => x.notice.id
def baseBook := sourceBook b.counter (ids b)

def fresh : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && fresh xs

def complete := fresh (ids b) && b.requests.all (fun x => reliable (file b x))

namespace Calendar
variable (es : List Event) (f : File P)
def proposal (c : Clock) (n : Nat) (p : Transfer P) : Transfer P :=
  {p with move := {p.move with effective := c (move n p)},
          consent := p.consent.map fun e => {e with effective := pad es e.effective}}

def readLetter (c : Clock) (x : Nat × Letter P) : Letter P :=
  {x.2 with
    sent := pad es x.2.sent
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
  opening := pad es f.opening
  completeThrough := endOf es f.complete
  proposal := proposal es c f.first.1 f.first.2
  terms := f.terms
  scope := f.scope
  payments := f.cash.map fun x => {x.2 with time := c (money x)}
  notices := f.letters.map (readLetter es c)
  proofs := f.proofs.map fun x => {x.2 with received := c (proofKey x)}

def price (c : Clock) : ClaimTransfer.Principal P where
  contract := f.contract
  dueDay := f.dueDay
  chain := {base := source es f c,subsequent := f.more.map fun x =>
    {x.2 with proposal := proposal es c x.1 x.2.proposal}}


end Calendar

def moment (c : Clock) := c (service (file b q))
def request (mode : AssignedSetoff.Reading) (c : Clock) : Case P :=
  let t := moment b q c
  let n := {q.notice with orderInDay := t.withinDay}
  let source := (Calendar.price (events b) (file b q) c).denominated
  ⟨⟨source,baseBook b,q.basis,n,[]⟩,t,t,(mode,q.early)⟩

theorem sameSource (other : Request P) (eq : q.notice.passive.target = other.notice.passive.target)
    (mode : AssignedSetoff.Reading) (c : Clock) :
    (request b q mode c).history.price = (request b other mode c).history.price := by
  unfold request file
  simp only [eq]
  rfl

def face (a : Case P) (k : Target P) : Option Nat := do
  let d ← (a.history.other.findDuty k).toOption
  return d.case.schedule.units

def guardKey (a : Case P) (js : Journal P) :=
  let k := a.history.notice.active.target
  match face a k with
  | none => false
  | some n => safe k n js &&
    safe a.history.notice.passive.target a.history.price.chain.base.claim.quantity js
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
