import Obligations.SecurityPayment
import Obligations.InterestForUse

namespace Obligations.SecurityPayment
open InterestForUse CurrencyClause
variable {Key Party : Type}

inductive InterestIssue where
  | account (why : Issue) | basis | accrual (why : InterestForUse.Issue) | rounding
  deriving DecidableEq

structure InterestBalance where
  accrued : Nat
  received : Nat
  deriving DecidableEq

def InterestBalance.outstanding (x : InterestBalance) := x.accrued-x.received
def InterestBalance.excess (x : InterestBalance) := x.received-x.accrued

/-- Плата за пользование по согласованному условию. Календарь содержит
применимую ставку и длину года. По умолчанию для редакции после 31.07.2016
используется ключевая ставка. Для иной отсылки календарь задаёт specificBps.
Дробные части суммируются до округления за период. -/
def File.interestThrough [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (day : Nat) (calendar : Nat → InterestForUse.Day) (rounding := Rounding.exact) :
    Except InterestIssue InterestBalance := do
  let h ← (f.history (.endOfDay day)).mapError InterestIssue.account
  let received := (h.atCut (.endOfDay day)).interestPaid
  let some c := f.terms.interest | return ⟨0,received⟩
  let .money _ := f.terms.asset | throw .basis
  if c.lastDay.any (· < c.fromExclusive) then throw .basis
  let through := min day (c.lastDay.getD day)
  if through ≤ c.fromExclusive then return ⟨0,received⟩
  let daily := fun d =>
    let balanceDay := match c.dayBalance with | .opening => d-1 | .closing => d
    let fund := (h.atCut (.endOfDay balanceDay)).fund
    let base := match c.base with | .held => fund.held | .untilReturned => fund.held+fund.toReturn
    interestOnDay base (.revised (some .agreement)) (calendar d)
  let total ← (accrueDays c.fromExclusive through daily).mapError InterestIssue.accrual
  let value ← (total.quote .one rounding).mapError (fun _ => InterestIssue.rounding)
  return ⟨value,received⟩

end Obligations.SecurityPayment
