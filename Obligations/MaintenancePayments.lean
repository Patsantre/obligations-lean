import Obligations.MaintenanceIndexation
import Obligations.BankPayment

/-! Две периодические денежные выплаты одному получателю на одном
основании. Сумма определяется за каждый период по его собственным данным.
Учитываются поступившие в счёт созревших требований переводы. Аванс
и судьба избытка требуют самостоятельного основания. -/

namespace Obligations.MaintenancePayments
open MaintenanceIndexation PaymentAllocation PaymentComponents

structure Installment where
  dueDay : Nat
  method : Method
  amountByTerms : Option Nat := none
  collectionCosts : Nat := 0
  rounding : CurrencyClause.Rounding := .exact

structure Award (Party : Type) where
  payer : Party
  recipient : Party
  purpose : Purpose
  initialAmount : Nat
  first : Installment
  second : Installment
  successive : first.dueDay < second.dueDay

def Award.period (a : Award Party) : Side → Installment
  | .first => a.first
  | .second => a.second

inductive Issue where
  | indexation (reason : MaintenanceIndexation.Issue)
  | allocation (reason : Unresolved)
  | advanceNeedsTerms
  | paymentsOutOfOrder
  deriving DecidableEq

structure Ledger where
  credited : Amounts := ⟨0, 0⟩
  unapplied : Nat := 0
  deriving DecidableEq

def Award.remaining (a : Award Party) (ledger : Ledger) (side : Side) (asOf : Nat) :
    Except Issue Debt := do
  let period := a.period side
  if asOf < period.dueDay then return ⟨0, 0, 0, 0⟩
  let amount ← (installmentAmount a.purpose a.initialAmount period.method period.amountByTerms
    period.rounding).mapError Issue.indexation
  let gross : Debt := ⟨period.collectionCosts, 0, amount, 0⟩
  let credited := match side with
    | .first => ledger.credited.first
    | .second => ledger.credited.second
  return (gross.settle credited).remaining

structure Transfer (Bank Place : Type) where
  wire : BankPayment.Wire Bank Place
  amount : Nat
  designation : Direction Side

/-- Сначала определяем, по какому периоду учитывать деньги. Затем общая
очерёдность ст. 319 внутри периода погашает признанные издержки и содержание. -/
def Award.book (a : Award Party) (ledger : Ledger) (day paid : Nat) (designation : Direction Side) :
    Except Issue Ledger := do
  let order := datedOrder a.first.dueDay a.second.dueDay .unsecured .unsecured day designation
  let amountFor : Side → Except Issue Nat := fun side => do
    if let .only chosen := order then
      if chosen ≠ side then return 0
      if day < (a.period side).dueDay then throw Issue.advanceNeedsTerms
    return (← a.remaining ledger side day).total
  let balances : Amounts := ⟨← amountFor .first, ← amountFor .second⟩
  let entry ← (order.credit balances paid).mapError Issue.allocation
  return ⟨⟨ledger.credited.first + entry.shares.first, ledger.credited.second + entry.shares.second⟩,
    ledger.unapplied + entry.unapplied⟩

def Award.postTransfer [DecidableEq Bank] (a : Award Party) (asOf : Nat)
    (state : Nat × Ledger) (t : Transfer Bank Place) : Except Issue (Nat × Ledger) := do
  let (lastDay, l) := state
  match t.wire.performanceDay with
  | none => return (lastDay, l)
  | some day =>
    if asOf < day then return (lastDay, l)
    if day < lastDay then throw .paymentsOutOfOrder
    return (day, ← a.book l day t.amount t.designation)

def Award.ledgerThrough [DecidableEq Bank] (a : Award Party)
    (transfers : List (Transfer Bank Place)) (asOf : Nat) : Except Issue Ledger := do
  let (_, ledger) ← transfers.foldlM (init := (0, Ledger.mk ⟨0, 0⟩ 0)) (a.postTransfer asOf)
  return ledger

/-- Требование именно содержания в копейках. Остаток издержек доступен
через remaining. Размер уже наступившей выплаты относится к её периоду. -/
def Award.claimAsOf [DecidableEq Bank] (a : Award Party) (transfers : List (Transfer Bank Place))
    (side : Side) (asOf : Nat) : Except Issue (Option (Obligation Party Nat)) := do
  let ledger ← a.ledgerThrough transfers asOf
  let debt ← a.remaining ledger side asOf
  return Money.paymentDuty a.payer a.recipient id debt.principal

end Obligations.MaintenancePayments
