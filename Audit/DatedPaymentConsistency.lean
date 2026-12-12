import Audit.PaymentConsistency
import Obligations.PerformanceTerm

namespace Obligations.Audit.DatedPaymentConsistency
open Consistency PerformanceTerm PaymentAllocation PaymentConsistency

structure Period where
  date : Nat
  count : Nat
  positive : 0 < count

structure Case where
  calendar : Calendar
  first : Period
  second : Period
  firstSecurity : Security
  secondSecurity : Security
  direction : Direction Side
  balances : Amounts
  paid : Nat

private def Period.valid (p : Period) (cal : Calendar) := cal.validDaysAfterDate p.date p.count

private def forWindows (c : Case) (day : Nat) (a b : Window) : PaymentConsistency.History :=
  ⟨c.balances, c.paid, datedOrder a.last b.last c.firstSecurity c.secondSecurity day c.direction⟩

private def posting (atTime : Assessment Case Unit) (a b : Window) :
    Assessment PaymentConsistency.History Unit :=
  ⟨forWindows atTime.history atTime.cut.day a b, atTime.cut, atTime.knownThrough, ()⟩

/-- Независимые календарные условия и ограничения платежа. Для выбора
очередности используется день исполнения, включая перенос конца срока. -/
def datedPayment : Model Case Unit PaymentConsistency.Source Side Nat Amounts where
  admissible t := t.knownThrough.before t.cut = false ∧ ∀ a b,
    t.history.first.valid t.history.calendar a → t.history.second.valid t.history.calendar b →
      (forWindows t.history t.cut.day a b).feasible
  possible t o := ∃ a b, t.history.first.valid t.history.calendar a ∧
    t.history.second.valid t.history.calendar b ∧ distribution.possible (posting t a b) o
  derives t rule side n := ∃ a b, t.history.first.valid t.history.calendar a ∧
    t.history.second.valid t.history.calendar b ∧ distribution.derives (posting t a b) rule side n
  satisfies := distribution.satisfies
  gap _ _ := False

theorem datedPayment_realizable : JointlyRealizable datedPayment := by
  intro t valid
  let c := t.history
  obtain ⟨a, _, ha⟩ := daysAfterDate_realizes c.calendar c.first.date c.first.count t.cut.day c.first.positive
  obtain ⟨b, _, hb⟩ := daysAfterDate_realizes c.calendar c.second.date c.second.count t.cut.day c.second.positive
  have accepted : distribution.admissible (posting t a b) := ⟨valid.1, valid.2 a b ha hb⟩
  obtain ⟨outcome, possible, all⟩ := distribution_realizable _ accepted
  refine ⟨outcome, ⟨a,b,ha,hb,possible⟩, ?_⟩
  intro rule side n derived
  obtain ⟨a',b',ha',hb',result⟩ := derived
  have sameA := daysAfterDate_compatible c.calendar c.first.date c.first.count a' a ha' ha
  have sameB := daysAfterDate_compatible c.calendar c.second.date c.second.count b' b hb' hb
  subst a'
  subst b'
  exact all rule side n result

theorem datedPayment_compatible : Compatible datedPayment :=
  joint_implies_compatible _ datedPayment_realizable

private def testCase (cal : Calendar) : Case :=
  ⟨cal, ⟨10,1,by decide⟩, ⟨10,2,by decide⟩, .unsecured, .unsecured, .absent, ⟨100,100⟩, 100⟩

private def credited (cal : Calendar) : Option Amounts := do
  let c := testCase cal
  let period := fun (p : Period) => (Term.daysAfterDate p.date p.count p.positive).schedule cal 12
  let .determined a := period c.first | none
  let .determined b := period c.second | none
  let h := forWindows c 12 a b
  return (← (h.order.allocate h.balances h.paid).toOption).val

example : credited {} = some ⟨100,0⟩ ∧ credited ⟨[11]⟩ = some ⟨50,50⟩ := ⟨rfl,rfl⟩

end Obligations.Audit.DatedPaymentConsistency
