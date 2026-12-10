import Obligations.ThirdPartyPayment

/-! Сарбаш, гл. 2, § 7, с. 61–62. Дефект партии картофеля и собственная
просрочка продавца. Учитываются п. 6 ст. 313, ст. 403 и п. 22 Пленума ВС
№ 54. Внешняя ответственность перед покупателем. -/

namespace Obligations.DefectiveDelivery
open ThirdPartyPayment

variable {Party Item : Type}

structure DeliveryCase (s : Sale Party Item) where
  performer : Party
  notSeller : performer ≠ s.seller
  notBuyer : performer ≠ s.buyer
  entrustment : Circumstance
  statutoryPerformerLiability : Bool
  dueDay : Nat
  deliveredOn : Nat
  hasDefect : Bool
  ownDelayAttributableToSeller : Bool

variable {s : Sale Party Item}

/-- Внешнее распределение ответственности при установленном недостатке
предоставления. Этот же выбор применяется к возложенному исполнению в гл. 5. -/
def respondent (debtor performer : Party) (entrustment : Circumstance) (directByLaw : Bool) : Party :=
  if entrustment == .absent || directByLaw then performer else debtor

/-- Ответчик по требованию, основанному на недостатке неденежного исполнения.
При возложении внешний должник отвечает по ст. 403, кроме специального
случая прямой ответственности исполнителя по закону. -/
def DeliveryCase.forDefect (c : DeliveryCase s) : Option Party :=
  if !c.hasDefect then none
  else some (respondent s.delivery.debtor c.performer c.entrustment c.statutoryPerformerLiability)

/-- Собственная просрочка проверяется независимо от вины или полномочий
третьего лица. В примере определены срок поставки и день фактической передачи. -/
def DeliveryCase.forOwnDelay (c : DeliveryCase s) : Option Party :=
  if c.dueDay < c.deliveredOn ∧ c.ownDelayAttributableToSeller = true
  then some s.delivery.debtor else none

/-- Для денежного требования дополнительно устанавливаются убытки, причинная
связь и прочие условия ответственности. Сумма выражена в рублях. -/
def DeliveryCase.defectLossClaim (c : DeliveryCase s) (provenLoss : Option Nat) :
    Option (Obligation Party (SaleAct Item)) := do
  let respondent ← c.forDefect
  let amount ← provenLoss
  Money.paymentDuty respondent s.delivery.creditor SaleAct.pay amount

theorem entrustedDeliveryKeepsDebtor (c : DeliveryCase s)
    (entrusted : c.entrustment ≠ .absent) (ordinary : c.statutoryPerformerLiability = false)
    (defect : c.hasDefect = true) : c.forDefect = some s.seller := by
  simp [DeliveryCase.forDefect, respondent, entrusted, ordinary, defect, Sale.delivery]

theorem initiativeSeparatesDefectAndDelay (c : DeliveryCase s)
    (noInstruction : c.entrustment = .absent) (defect : c.hasDefect = true)
    (late : c.dueDay < c.deliveredOn) (own : c.ownDelayAttributableToSeller = true) :
    c.forDefect = some c.performer ∧ c.forOwnDelay = some s.seller ∧ c.performer ≠ s.seller := by
  simp [DeliveryCase.forDefect, respondent, DeliveryCase.forOwnDelay, Sale.delivery, noInstruction, defect,
    late, own, c.notSeller]

/-- Самостоятельный исполнитель поставил заражённую партию. Для примера
убыток от повреждения другого картофеля оценён в 50 рублей. -/
example :
    let sale : Sale String String := ⟨"продавец", "покупатель", "картофель", 120⟩
    let c : DeliveryCase sale :=
      ⟨"поставившее лицо", by decide, by decide, .absent, false, 8, 11, true, true⟩
    let delegated : DeliveryCase sale := { c with entrustment := .existsButNotKnowable }
    c.defectLossClaim (some 50) = some ⟨"поставившее лицо", "покупатель", .perform (.pay 50)⟩ ∧
    delegated.defectLossClaim (some 50) = some ⟨"продавец", "покупатель", .perform (.pay 50)⟩ ∧
    c.defectLossClaim none = none ∧ c.forOwnDelay = some "продавец" :=
  ⟨rfl, rfl, rfl, rfl⟩

end Obligations.DefectiveDelivery
