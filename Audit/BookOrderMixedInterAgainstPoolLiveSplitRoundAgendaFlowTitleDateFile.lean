import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleAccount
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
structure Sale (P : Type) where
  number : Nat
  time : Moment
  deed : Deed P
  parent : Option String := none

structure Letter (P : Type) where
  number : Nat
  key : Key P
  notice : ClaimTransfer.Notice String P

structure Order (P : Type) where
  id : String
  actual : P
  parent : Option String := none
  collection : ClaimTransfer.CollectionRule := .all

structure CaseFile (P : Type) where
  base : Flow.File P
  sales : List (Sale P) := []
  letters : List (Letter P) := []
  orders : List (Order P) := []

inductive Row (P : Type) where
  | sale (s : Sale P)
  | act (x : Flow.Item P)

def tag : Row P → Tag
  | .sale s => extra s.time 38 s.number
  | .act x => Flow.tag x

def sent (m : Letter P) := extra m.notice.sent 39 m.number
def delivery (m : Letter P) (t : Moment) := extra t 40 m.number
def evidence (m : Letter P) (t : Moment) := extra t 41 m.number
def againAt (m : Letter P) (t : Moment) := extra t 42 m.number

def dates (m : Letter P) : List Tag :=
  let arrival := match m.notice.delivery with
    | .received t | .deemed t => [delivery m t]
    | _ => []
  sent m :: (arrival ++ (m.notice.confirmed.map (evidence m)).toList ++
    (m.notice.mayPayOldAgain.map (againAt m)).toList)

def keys (f : CaseFile P) :=
  Flow.keys f.base ++ (f.sales.map (fun s => tag (.sale s)) ++ f.letters.bind dates)

def mail (c : Clock) (m : Letter P) : ClaimTransfer.Notice String P :=
  {m.notice with
    sent := c (sent m)
    confirmed := m.notice.confirmed.map (c ∘ evidence m)
    mayPayOldAgain := m.notice.mayPayOldAgain.map (c ∘ againAt m)
    delivery := match m.notice.delivery with
    | .received t => .received (c (delivery m t))
    | .deemed t => .deemed (c (delivery m t))
    | d => d}

def proposal (c : Clock) (s : Sale P) : ClaimTransfer.Proposal String P :=
  let d := s.deed
  {id := d.id,move := ⟨d.key.1,d.key.2.2.1,d.seller,d.buyer,c (tag (.sale s))⟩,
   route := .agreement true true}

def distinct : List String → Bool
  | [] => true
  | x :: xs => x != "" && !(xs.contains x) && distinct xs

def unique (f : CaseFile P) :=
  Titles.Former.fresh Sale.number f.sales && distinct (f.sales.map (fun s => s.deed.id)) &&
  Titles.Former.fresh Letter.number f.letters && distinct (f.orders.map Order.id) &&
  Flow.valid f.base && (keys f).all (fun k => f.base.docket.through.day < k.1.day)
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
