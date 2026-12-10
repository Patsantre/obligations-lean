import Obligations.PlaceOfPerformance

/-! Сарбаш, гл. 2, § 10, с. 71–73. Место и момент исполнения безналичного
платежа. Пункт 26 постановления Пленума ВС РФ от 22.11.2016 № 54. -/

namespace Obligations.BankPayment
open PaymentAllocation DesignatedPayment PlaceOfPerformance

/-- Один перевод по указанному договору, по верным реквизитам, из исходного
состояния расчётов. Даты относятся именно к этому переводу. none означает,
что на рассматриваемом горизонте соответствующего зачисления не произошло.
Счёт продавца обслуживает указанный банк. Специального режима расчётов нет. -/
structure Wire (Bank Place : Type) where
  payerBank : Bank
  creditorBank : Bank
  creditorOffice : Place
  creditedToCreditorBank : Option Nat
  creditedToCreditorAccount : Option Nat

def Wire.place (t : Wire Bank Place) (s : Sale Party Item) (address : Party → Place) : Place :=
  initialPlace s.payment address (.wire t.creditorOffice)

def Wire.performanceDay [DecidableEq Bank] (t : Wire Bank Place) : Option Nat :=
  if t.payerBank = t.creditorBank then t.creditedToCreditorAccount else t.creditedToCreditorBank

/-- Срез на конец дня. Каждый срез считается из одних и тех же исходных
остатков до этого перевода. Встречная обязанность по той же продаже известна
по номеру договора. Сумма платежа выражена в копейках. -/
def Wire.accountsAsOf [DecidableEq Bank] [DecidableEq IdType] (t : Wire Bank Place)
    {sales : Sales IdType Party Item} (opening : Accounts sales) (id : IdType)
    (amount asOf : Nat) : Except Unresolved (Accounts sales) :=
  match t.performanceDay with
  | some day =>
    if day ≤ asOf then (opening.payById id day amount).map (fun r => r.after)
    else .ok opening
  | none => .ok opening

theorem postedOnPerformanceDay [DecidableEq Bank] [DecidableEq IdType] (t : Wire Bank Place)
    {sales : Sales IdType Party Item} (opening : Accounts sales) (id : IdType)
    (amount day : Nat) (credited : t.performanceDay = some day) :
    t.accountsAsOf opening id amount day = (opening.payById id day amount).map (fun r => r.after) := by
  simp [Wire.accountsAsOf, credited]

private def sales : Sales String String Nat := ⟨"продавец", "покупатель",
  ⟨"А", 17, 120, 8, .unsecured⟩, ⟨"Б", 18, 120, 8, .unsecured⟩, by decide⟩
private def opening : Accounts sales := ⟨sales.opening, {}, {}⟩
private def balances (wire : Wire Nat String) (day : Nat) :=
  (wire.accountsAsOf opening "А" 10000 day).map (fun a => a.prices.balances)

/-- По А покупатель перечисляет 100 из 120 рублей. При разных банках значимо
зачисление на корсчёт банка продавца в день 12. При общем банке — запись
на счёте самого продавца в день 13. Вторую продажу этот перевод не затрагивает. -/
example :
    let betweenBanks : Wire Nat String := ⟨1, 2, "Пермь", some 12, some 13⟩
    let sameBank : Wire Nat String := ⟨2, 2, "Пермь", none, some 13⟩
    let stillInTransit : Wire Nat String := ⟨1, 2, "Пермь", none, none⟩
    betweenBanks.place (sales.sale .first) (fun _ => "Москва") = "Пермь" ∧
    balances betweenBanks 11 = .ok ⟨12000, 12000⟩ ∧
    balances betweenBanks 12 = .ok ⟨2000, 12000⟩ ∧
    balances sameBank 12 = .ok ⟨12000, 12000⟩ ∧
    balances sameBank 13 = .ok ⟨2000, 12000⟩ ∧
    balances stillInTransit 20 = .ok ⟨12000, 12000⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Срез одной продажи на день 13. Покупатель частично оплатил цену, но
отказался от товара на другом складе. По договору оплата самостоятельна,
обе обязанности уже возникли, иных передач и платежей не было. -/
example :
    let s := sales.sale .first
    let w : PerformanceTerm.Window := ⟨11, 13, by decide⟩
    let place := initialPlace s.delivery (fun _ => "Москва") (.businessGoods "Б" true)
      (some (.contract, "А"))
    let offer : Tender String := ⟨12, "Б", false⟩
    let wire : Wire Nat String := ⟨1, 2, "Пермь", some 12, some 13⟩
    offer.assess place w (.betweenBusinesses none) = (.withinPeriod, false) ∧
    (offer.delivery s w).DueAndOutstanding 13 ∧
    balances wire 13 = .ok ⟨2000, 12000⟩ := by
  exact ⟨rfl, ⟨by decide, trivial⟩, rfl⟩

end Obligations.BankPayment
