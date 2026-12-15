import Audit.BookOrderMixedInterAgainstReadings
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
namespace OriginSale
structure Request (P : Type) where
  sale : Titles.Former.Sale P
  unit : String
  opening : Moment
  complete : Moment
  due : Nat
  cash : Queue P
  book : Ledger P
  basis : AssignedSetoff.Basis P
  notice : Setoff.Notice P

variable (q : Request P)
def other : Ledger P :=
  {q.book with duties := q.book.duties.filter fun d => d.target != q.sale.source.target}
def file := dossier q.sale q.unit q.opening q.complete q.due q.cash (other q) q.basis q.notice
def cut := (service (file q)).1

structure Before where
  held : Nat
  kept : Nat
  deriving DecidableEq

variable (v : Before)
def funds (z : Titles.Former.Record P) :=
  z.out.remaining q.sale.source.target (cut q) (.part q.sale.part) = .ok v.held ∧
  z.out.remaining q.sale.source.target (cut q) = .ok (v.kept + v.held)

def inspectFunds (z : Titles.Former.Record P) :=
  (z.out.remaining q.sale.source.target (cut q) (.part q.sale.part)).toOption == some v.held &&
  (z.out.remaining q.sale.source.target (cut q)).toOption == some (v.kept + v.held)

theorem funds_exact (z : Titles.Former.Record P) :
    inspectFunds q v z = true ↔ funds q v z := by
  unfold inspectFunds funds
  cases z.out.remaining q.sale.source.target (cut q) (.part q.sale.part) <;>
    cases z.out.remaining q.sale.source.target (cut q) <;> simp [Except.toOption]

def scope (c : Clock) :=
  let f := file q
  let t := c (service f)
  q.cash.all (fun p => (c (point p)).before t) &&
    match (price f c).denominated.grant t with
    | .ok (some g) => decide (g.part = q.sale.part ∧ g.time = c (Titles.Former.transfer q.sale))
    | _ => false

def beforeCheck := Titles.Former.replay q.sale [] (cut q) q.book q.cash (inspectFunds q v)
def afterCheck (test : Output P → Bool) :=
  primary (file q) fun z => decide (z.holderBefore = v.held ∧ z.retained = v.kept) && test z

def reconcile (test : Output P → Bool) :=
  both (timed (Against.keys (file q)) (scope q)) (both (beforeCheck q v) (afterCheck q v test))

def matchesBoth (r : Relation) (test : Output P → Bool) :=
  let f := file q
  let c := stamp (Against.keys f) r
  scope q c = true ∧
    (∃ z, Titles.Former.history q.sale [] (cut q) q.book q.cash r z ∧ funds q v z) ∧
    reliable f = true ∧ ∃ o, verified (input f .sarbash2016 c) o ∧
      (o.holderBefore = v.held ∧ o.retained = v.kept) ∧ test o = true

theorem reconcile_exact {r : Relation} (hr : chronological r) (test : Output P → Bool) :
    (reconcile q v test).run r = true ↔ matchesBoth q v r test := by
  simp only [reconcile,both,Bool.and_eq_true,timed_exact hr,beforeCheck,
    Titles.Former.replay_exact _ _ _ _ _ hr,funds_exact,afterCheck,primary_exact _ _ hr,
    supported,decide_eq_true_eq,matchesBoth]
end OriginSale
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
