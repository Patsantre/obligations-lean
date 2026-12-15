import Audit.BookOrderMixedLedger
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

namespace Chain
variable (d : Offset)
def payment : Entry := .pay d.payment d.allocation
def declaration : Entry := .offset d.delivered d.document d.limit
def initial : State := ⟨d.debts,d.counter,0,0⟩
def report (t : State) : PaymentSetoffHistory.Balances :=
  ⟨t.debts.first,t.debts.second,t.counter,t.used,t.unused⟩

theorem two_steps (early : Bool) :
    (book (initial d) (if early then [declaration d,payment d] else [payment d,declaration d])).map report =
      PaymentSetoffHistory.bookAmounts d.debts d.counter d.limit d.payment.proceeds d.allocation early := by
  let before : PaymentAllocation.Amounts :=
    if early then ⟨d.debts.first - min d.debts.first (min d.counter d.limit),d.debts.second⟩
    else d.debts
  let offset := min d.debts.first (min d.counter d.limit)
  let a := if early then offset else 0
  let endState (v : PaymentAllocation.Distribution before d.payment.proceeds) : State :=
    ⟨⟨before.first - v.shares.first,before.second - v.shares.second⟩,
      d.counter - a,0 + a,0 + v.unapplied⟩
  let lhs (z : Except PaymentAllocation.Unresolved
      (PaymentAllocation.Distribution before d.payment.proceeds)) :=
    ((z.bind fun v => Except.ok (endState v)).bind fun t =>
      book t (if early then [] else [declaration d])).map report
  let rhs (z : Except PaymentAllocation.Unresolved
      (PaymentAllocation.Distribution before d.payment.proceeds)) :=
    z.bind fun v =>
      let left := before.first - v.shares.first
      let n := min (if early then d.debts.first else left) (min d.counter d.limit)
      Except.ok (PaymentSetoffHistory.Balances.mk (if early then left else left - n)
        (d.debts.second - v.shares.second) (d.counter - n) n v.unapplied)
  have same (z) : lhs z = rhs z := by
    cases early <;> cases z <;>
      simp [lhs,rhs,Except.map,Except.bind,endState,book,step,declaration,report,a,offset,before]
  exact (by cases early <;> exact same (d.allocation.credit before d.payment.proceeds))

theorem pair_exact (r : Relation) :
    (book (initial d) (sort r [declaration d,payment d])).map report = d.result r := by
  change _ = PaymentSetoffHistory.bookAmounts _ _ _ _ _ (r d.comparisonKey)
  rw [← two_steps]
  have ne : declaration d ≠ payment d := by simp [declaration,payment]
  simp only [sort,place,if_neg ne]
  rfl
end Chain

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
