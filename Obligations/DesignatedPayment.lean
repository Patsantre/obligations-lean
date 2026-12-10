import Obligations.PaymentComponents
import Obligations.PaymentAllocation

/-! Совместное применение ст. 319.1 и 319 при платеже с назначением.
Покупатель указал один из двух договоров в момент перечисления. По каждому
договору уже установлены собственные издержки, проценты и очередность. -/

namespace Obligations.DesignatedPayment
open PaymentComponents PaymentAllocation

/-- Цена хранится в общей позиции продаж. Здесь указаны прочие причитающиеся
суммы по тому же договору, в копейках, и применимая к нему очередность. -/
structure Charges where
  costs : Nat := 0
  useInterest : Nat := 0
  delayInterest : Nat := 0
  priority : Priority := statutory

variable {Id Party Item : Type}

structure Accounts (s : Sales Id Party Item) where
  prices : Position s
  first : Charges
  second : Charges

variable {s : Sales Id Party Item}

def Accounts.charges (a : Accounts s) : Side → Charges
  | .first => a.first
  | .second => a.second

def other : Side → Side
  | .first => .second
  | .second => .first

def Accounts.debt (a : Accounts s) (side : Side) : Debt :=
  let (charges, price) := match side with
    | .first => (a.first, a.prices.balances.first)
    | .second => (a.second, a.prices.balances.second)
  ⟨charges.costs, charges.useInterest, price, charges.delayInterest⟩

structure Receipt (s : Sales Id Party Item) where
  after : Accounts s
  unapplied : Nat

/-- Указание на договор определяет, где засчитать платёж. Только часть,
зачтённая в цену по очередности внутри этого договора, поступает в общий
расчёт остатков цен. Излишек по назначенному договору сохраняется отдельно. -/
def Accounts.payById [DecidableEq Id] (a : Accounts s) (id : Id) (day paid : Nat) :
    Except Unresolved (Receipt s) := do
  let side ← (s.lookup id).elim (.error Unresolved.unknownContract) Except.ok
  let charges := a.charges side
  let debt := a.debt side
  let result := debt.settle paid charges.priority
  let principalPaid := debt.principal - result.remaining.principal
  let entry ← a.prices.post day (.atPayment side) principalPaid
  let chargesAfter := { charges with
    costs := result.remaining.costs
    useInterest := result.remaining.useInterest
    delayInterest := result.remaining.delayInterest }
  let after := match side with
    | .first => { a with prices := entry.after, first := chargesAfter }
    | .second => { a with prices := entry.after, second := chargesAfter }
  return ⟨after, result.unapplied⟩

/-- Для любого распознанного номера результат по выбранному договору
точно совпадает с расчётом по ст. 319. Все суммы по второму договору
сохраняются. Излишек совпадает с остатком нераспределённого платежа. -/
theorem designatedResult [DecidableEq Id] (a : Accounts s) (id : Id) (day paid : Nat)
    (side : Side) (identified : s.lookup id = some side) :
    let localResult := (a.debt side).settle paid (a.charges side).priority
    (a.payById id day paid).map (fun r => (r.after.debt side, r.after.debt (other side), r.unapplied)) =
      .ok (localResult.remaining, a.debt (other side), localResult.unapplied) := by
  have bound := remainingPrincipalBound (a.debt side) paid (a.charges side).priority
  have cap := Nat.sub_le (a.debt side).principal ((a.debt side).settle paid (a.charges side).priority).remaining.principal
  cases side <;>
    simp only [Accounts.debt, Accounts.charges] at bound cap <;>
    have room : ¬ a.prices.balances.total <
      _ := Nat.not_lt_of_ge (Nat.le_trans cap (by unfold Amounts.total; omega)) <;>
    simp [Accounts.payById, identified, Accounts.debt, Accounts.charges, Position.post, Order.allocate, Sales.order, datedOrder,
      room, cap, Posted.after, other, Except.map, bind, Except.bind, pure, Except.pure, Nat.sub_sub_self bound]

/-- Одна продажа с процентами за коммерческий кредит и расходами по взысканию.
По второй продаже те же лица и та же цена. В примерах суммы в копейках. -/
private def sales : Sales String String Nat where
  seller := "продавец"
  buyer := "покупатель"
  first := ⟨"А", 17, 120, 8, .unsecured⟩
  second := ⟨"Б", 17, 120, 8, .unsecured⟩
  distinct := by decide

private def accounts (priority : Priority := statutory) : Accounts sales where
  prices := sales.opening
  first := { costs := 2000, useInterest := 3000, delayInterest := 1000, priority }
  second := {}

private def principalFirst : Priority := ⟨.principal, .costs, .useInterest, by decide⟩

/-- По А уплачено 100 рублей. Законная очередь оставляет 70 рублей цены
и 10 рублей процентов за просрочку. По Б сохраняются все 120 рублей.
При действительном соглашении о первоочередном погашении цены по А
тот же платёж оставляет 20 рублей цены и все три дополнительные суммы. -/
example :
    let byLaw := (accounts statutory).payById "А" 10 10000
    let agreed := (accounts principalFirst).payById "А" 10 10000
    byLaw.map (fun r => (r.after.debt .first, r.after.debt .second, r.unapplied)) =
      .ok (⟨0, 0, 7000, 1000⟩, ⟨0, 0, 12000, 0⟩, 0) ∧
    byLaw.map (fun r => r.after.prices.claim .first) =
      .ok (some ⟨"покупатель", "продавец", .perform (.pay 70)⟩) ∧
    agreed.map (fun r => r.after.debt .first) = .ok ⟨2000, 3000, 2000, 1000⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- Второй платёж по А покрывает все оставшиеся 80 рублей с избытком
в 5 рублей. Требование цены по А закрыто, остаток по Б сохраняется. -/
example :
    let run := do
      let first ← (accounts statutory).payById "А" 10 10000
      first.after.payById "А" 11 8500
    run.map (fun r => (r.after.debt .first, r.after.prices.claim .first,
      r.after.debt .second, r.unapplied)) =
      .ok (⟨0, 0, 0, 0⟩, none, ⟨0, 0, 12000, 0⟩, 500) := rfl

end Obligations.DesignatedPayment
