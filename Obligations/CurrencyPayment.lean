import Obligations.CurrencyClause
import Obligations.BankPayment

/-! Валютная оговорка в той же купле-продаже. По рассматриваемой цене
причитается только основной долг. Каждый банковский перевод относится
к этой продаже и установлен в выписке один раз. -/

namespace Obligations.CurrencyPayment
open CurrencyClause BankPayment

structure Amount where
  medium : Medium
  minorUnits : Nat
  deriving DecidableEq, Repr

/-- Остаток учитывается в единицах долга. Излишек — в валюте платежа. -/
structure Balance where
  outstanding : Nominal
  excess : Nat := 0
  deriving DecidableEq, Repr

def Balance.credit (b : Balance) (c : Conversion) (paid : Amount) : Except Issue Balance := do
  if paid.medium ≠ c.medium then throw .wrongMedium
  let full := b.outstanding.quote c.rate c.rounding
  if let .ok amountDue := full then
    if amountDue ≤ paid.minorUnits then
      return ⟨0, b.excess + (paid.minorUnits - amountDue)⟩
  -- Меньший платёж погашает точную долю номинала. Округление остатка
  -- в валюте долга могло бы изменить размер следующего платежа.
  let covered : Nominal := ⟨paid.minorUnits * c.rate.debtUnits, c.rate.paymentUnits,
    c.rate.positivePayment⟩
  if b.outstanding.numerator * covered.denominator < covered.numerator * b.outstanding.denominator then
    throw .paymentRoundingNeeded
  return { b with outstanding := b.outstanding.subtract covered }

structure Transfer (Bank Place : Type) where
  wire : Wire Bank Place
  paid : Amount
  /-- Если установлена конкретная погашаемая часть в единицах долга, её
  рублёвый эквивалент сверяется с поступившей суммой, включая округление. -/
  installment : Option Nat := none

private def book (terms : Clause) (e : Evidence) (day : Nat) (b : Balance)
    (t : Transfer Bank Place) : Except Issue Balance := do
  let rule ← terms.rule
  if t.paid.medium ≠ rule.medium then throw .wrongMedium
  if b.outstanding.numerator = 0 && t.installment.isNone then
    return { b with excess := b.excess + t.paid.minorUnits }
  let c ← rule.atPayment e day
  match t.installment with
  | none => b.credit c t.paid
  | some part =>
    if part = 0 ∨ b.outstanding.numerator < part * b.outstanding.denominator then throw .installmentMismatch
    let due ← c.rate.quote part c.rounding
    if due ≠ t.paid.minorUnits then throw .installmentMismatch
    return { b with outstanding := b.outstanding.subtract (.whole part) }

/-- Срез из исходной цены. Вход — относящиеся к ней переводы в фактической
очерёдности исполнения. Для каждого берётся его собственный день зачисления. -/
def balanceAsOf [DecidableEq Bank] (sale : Sale Party Item Price) (e : Evidence)
    (transfers : List (Transfer Bank Place)) (asOf : Nat) : Except Issue Balance := do
  let (_, balance) ← transfers.foldlM (init := (0, Balance.mk (.whole sale.price.amount) 0))
    fun (previous, b) transfer => do
      match transfer.wire.performanceDay with
      | none => return (previous, b)
      | some day =>
        if asOf < day then return (previous, b)
        if day < previous then throw .outOfOrder
        return (day, ← book sale.price.terms e day b transfer)
  return balance

theorem missingRateOnTransfer [DecidableEq Bank] (sale : Sale Party Item Price)
    (e : Evidence) (t : Transfer Bank Place) (v : Valuation) (u : DebtUnit) (day cut : Nat)
    (terms : sale.price.terms = .equivalent u v) (positive : sale.price.amount ≠ 0)
    (credited : t.wire.performanceDay = some day) (visible : day ≤ cut)
    (rubles : t.paid.medium = .rubles) (missing : v.rateOn e u day = .error .rateEvidenceMissing) :
    balanceAsOf sale e [t] cut = .error .rateEvidenceMissing := by
  simp [balanceAsOf,List.foldlM,credited,Nat.not_lt_of_ge visible,book,terms,
    Clause.rule,PaymentRule.medium,rubles,Nominal.whole,positive,PaymentRule.atPayment,
    missing,Nat.not_lt_zero,bind,Except.bind,pure,Except.pure]

/-- Какое исполнение цены причиталось бы при платеже в указанный день.
В этот расчёт передаётся остаток после уже учтённых переводов. -/
def claimOn (sale : Sale Party Item Price) (e : Evidence) (b : Balance) (day : Nat) :
    Except Issue (Option (Obligation Party Amount)) := do
  if b.outstanding.numerator = 0 then return none
  let rule ← sale.price.terms.rule
  let c ← rule.atPayment e day
  let amount ← b.outstanding.quote c.rate c.rounding
  return Money.paymentDuty sale.buyer sale.seller (Amount.mk c.medium) amount

def claimAsOf [DecidableEq Bank] (sale : Sale Party Item Price) (e : Evidence)
    (transfers : List (Transfer Bank Place)) (asOf : Nat) := do
  let b ← balanceAsOf sale e transfers asOf
  claimOn sale e b asOf

def inKopecks (sale : Sale Party Item) : Sale Party Item Price :=
  ⟨sale.seller, sale.buyer, sale.item, ⟨sale.priceRubles * 100, .rubles⟩⟩

theorem sameDelivery (sale : Sale Party Item) : (inKopecks sale).delivery = sale.delivery := rfl

theorem closedClaim (sale : Sale Party Item Price) (e : Evidence) (day excess : Nat) :
    claimOn sale e ⟨0, excess⟩ day = .ok none := rfl

/-- При известном курсе и соблюдении валюты полный платёж погашает
номинальный остаток. Весь излишек точно сохраняется в валюте платежа. -/
theorem fullPayment (b : Balance) (c : Conversion) (due paid : Nat)
    (quoted : b.outstanding.quote c.rate c.rounding = .ok due) (enough : due ≤ paid) :
    b.credit c ⟨c.medium, paid⟩ = .ok ⟨0, b.excess + (paid - due)⟩ := by
  simp [Balance.credit, quoted, enough, bind, Except.bind, pure, Except.pure]

/-- По любому положительному курсу меньший платёж погашает ровно
полученную сумму, делённую на курс. -/
theorem partialPayment (b : Balance) (c : Conversion) (due paid : Nat)
    (quoted : b.outstanding.quote c.rate c.rounding = .ok due) (smaller : paid < due)
    (within : paid * c.rate.debtUnits * b.outstanding.denominator ≤
      b.outstanding.numerator * c.rate.paymentUnits) :
    let covered : Nominal := ⟨paid * c.rate.debtUnits, c.rate.paymentUnits, c.rate.positivePayment⟩
    b.credit c ⟨c.medium, paid⟩ = .ok { b with outstanding := b.outstanding.subtract covered } := by
  simp [Balance.credit, quoted, Nat.not_le_of_lt smaller, Nat.not_lt_of_ge within,
    bind, Except.bind, pure, Except.pure]

end Obligations.CurrencyPayment
