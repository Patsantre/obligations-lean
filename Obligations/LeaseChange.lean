import Obligations.UnilateralExercise

/-! Сарбаш, с. 45–47. Частная аренда с нерегулируемой ставкой.
Арендодатель делает одно заявление. Моделируются целые периоды, за которые
по условиям примера плата определяется на начало периода. Фактическое
пользование после прекращения и неполные периоды требуют иных правил. -/

namespace Obligations.LeaseChange
open UnilateralExercise

inductive Action where
  | setRent (rubles : Nat)
  | terminate
  deriving DecidableEq

structure Lease (Party : Type) where
  agreement : Agreement Party Action  -- заявитель — арендодатель
  initialRent : Nat

variable {Party : Type} (lease : Lease Party)

/-- Состояние договора. some 0 означает действующую нулевую ставку,
none — действие аренды прекратилось. -/
def Lease.rateAt (n : Notice lease.agreement) (day : Nat) : Option Nat :=
  if lease.agreement.inEffect n day then
    match n.act with
    | .setRent amount => some amount
    | .terminate => none
  else some lease.initialRent

structure Period where
  firstDay : Nat
  payableOn : Nat
  inOrder : firstDay ≤ payableOn

/-- Для п. 22 постановления Пленума ВАС № 73 юрист устанавливает рост,
несоразмерный изменению ставок аналогичной аренды, и существенное
превышение этих ставок. Средняя ставка относится к сопоставимому периоду. -/
structure MarketFacts where
  comparableRent : Nat
  disproportionateGrowth : Bool
  significantExcess : Bool

/-- Взыскуемая плата за целый период в пределах проверенных обстоятельств.
Ограничение взыскания применяется к договорному праву арендодателя
увеличить плату. Оно не переписывает ставку для последующих периодов. -/
def Lease.collectible (n : Notice lease.agreement) (p : Period) (asOf : Nat)
    (review : Option MarketFacts := none) : Nat :=
  if asOf < p.payableOn then 0 else
  match lease.rateAt n p.firstDay with
  | none => 0
  | some rent =>
    match review with
    | some m =>
      if lease.agreement.inEffect n p.firstDay && lease.agreement.origin n.act == some .contract &&
          decide (lease.initialRent < rent) && m.disproportionateGrowth && m.significantExcess
      then min rent m.comparableRent else rent
    | none => rent

/-- Платёж уже принят в счёт именно этого периода. Вычисляем остаток в пределах
взыскуемой суммы. Избыток над ней не распределяем по другим основаниям. -/
def Lease.claim (n : Notice lease.agreement) (p : Period) (asOf credited : Nat)
    (review : Option MarketFacts := none) :=
  Money.paymentDuty lease.agreement.addressee lease.agreement.actor id
    (lease.collectible n p asOf review - credited)

theorem earlierPeriodKeepsRate (n : Notice lease.agreement) (p : Period) (asOf : Nat)
    (earlier : lease.agreement.inEffect n p.firstDay = false) (due : p.payableOn ≤ asOf)
    (review : Option MarketFacts) : lease.collectible n p asOf review = lease.initialRent := by
  cases review <;> simp [Lease.collectible, Lease.rateAt, earlier, Nat.not_lt_of_ge due]

theorem terminationEndsFutureRent (n : Notice lease.agreement) (p : Period) (asOf credited : Nat)
    (withdrawal : n.act = .terminate) (active : lease.agreement.inEffect n p.firstDay = true)
    (review : Option MarketFacts) : lease.claim n p asOf credited review = none := by
  simp [Lease.claim, Lease.collectible, Lease.rateAt, withdrawal, active, Money.paymentDuty]

/-- Заявление о повышении вступило в силу до начала периода. При доказанном
злоупотреблении подлежит взысканию только часть в пределах рынка. -/
theorem provenExcessLimitsCollection (n : Notice lease.agreement) (p : Period) (asOf amount market : Nat)
    (change : n.act = .setRent amount) (active : lease.agreement.inEffect n p.firstDay = true)
    (source : lease.agreement.origin n.act = some .contract) (increase : lease.initialRent < amount)
    (excess : market < amount) (due : p.payableOn ≤ asOf) :
    lease.rateAt n p.firstDay = some amount ∧
      lease.collectible n p asOf (some ⟨market, true, true⟩) = market := by
  have grant : lease.agreement.origin (.setRent amount) = some .contract := change ▸ source
  simp [Lease.collectible, Lease.rateAt, active, grant, change, increase,
    Nat.not_lt_of_ge due, Nat.min_eq_right (Nat.le_of_lt excess)]


private def premises (relation : BusinessRelation) : Lease String where
  initialRent := 100
  agreement := {
    reference := "Аренда-1"
    actor := "арендодатель"
    addressee := "арендатор"
    business := relation
    grant := fun
      | .setRent _ => { clause := true, noticeDays := 5 }
      | .terminate => { clause := true, noticeDays := 10, agreedFee := 40 } }

/-- Договор относит изменение к периоду, начавшемуся после вступления
уведомления в силу или в этот день. Повторных повышений не было.
До оплаты по новому периоду не хватает 30 рублей (120 минус 90). -/
example :
    let l := premises .both
    let msg : Notice l.agreement := ⟨.setRent 120, .received 10, true, false⟩
    l.rateAt msg 14 = some 100 ∧ l.rateAt msg 15 = some 120 ∧
    l.collectible msg ⟨5, 18, by decide⟩ 18 = 100 ∧
    l.collectible msg ⟨15, 25, by decide⟩ 24 = 0 ∧
    l.claim msg ⟨15, 25, by decide⟩ 25 90 =
      some ⟨"арендатор", "арендодатель", .perform 30⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- То же уведомление в смешанном договоре. Заявитель-предприниматель,
специального разрешения на договорную оговорку нет. -/
example :
    let l := premises .actorOnly
    let msg : Notice l.agreement := ⟨.setRent 120, .received 10, true, false⟩
    l.agreement.origin msg.act = none ∧ l.rateAt msg 25 = some 100 := ⟨rfl, rfl⟩

/-- При повышении со 100 до 180 суд установил оба обстоятельства п. 22.
Для сопоставимого периода рыночная ставка 130. Одной только цифры 130,
без доказанного непропорционального роста, для предела взыскания недостаточно. -/
example :
    let l := premises .both
    let msg : Notice l.agreement := ⟨.setRent 180, .deemedDelivered 10, true, false⟩
    let p : Period := ⟨15, 25, by decide⟩
    l.rateAt msg 15 = some 180 ∧ l.collectible msg p 25 (some ⟨130, true, true⟩) = 130 ∧
    l.collectible msg p 25 (some ⟨130, false, true⟩) = 180 := ⟨rfl, rfl, rfl⟩

/-- Согласованный свободный выход из коммерческой аренды с платой.
Заявитель платит контрагенту. Ранее возникшая арендная плата, напротив,
причитается заявителю. Рассматриваем возврат помещения к началу нового периода. -/
example :
    let l := premises .both
    let exit : Notice l.agreement := ⟨.terminate, .received 10, true, false⟩
    l.rateAt exit 19 = some 100 ∧ l.rateAt exit 20 = none ∧
    l.agreement.feeDuty exit 19 id = (none : Option (Obligation String Nat)) ∧
    l.agreement.feeDuty exit 20 id = some ⟨"арендодатель", "арендатор", .perform 40⟩ ∧
    l.claim exit ⟨5, 18, by decide⟩ 25 0 = some ⟨"арендатор", "арендодатель", .perform 100⟩ ∧
    l.claim exit ⟨20, 30, by decide⟩ 30 0 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Obligations.LeaseChange
