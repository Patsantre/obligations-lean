import Obligations.IndividualDelivery
import Obligations.SaleLifecycle

/-! Проверка исправлений к ревизии 6ea5e72 по Сарбашу (2016).
Все требования относятся к одному продавцу, покупателю и станку. -/
namespace Obligations.Audit.InKindDamages

open Damages Damages.IndividualDelivery
open Surety (Moment)

private def day (n : Nat) : Moment := ⟨n, 24⟩
private def yes (n : Nat) := ClaimTransfer.Statutory.Evidence.decided true (day n)
private def sale : Sale String String := ⟨"продавец", "покупатель", "станок № 8", 100⟩
private def ref : Ref String String :=
  ⟨"купля-продажа", "передать станок", "нарушение срока передачи", sale.seller, sale.buyer, day 11⟩
private def valueId := "стоимость неполученного исполнения"
private def delayId := "отдельные расходы из-за задержки"
private def head (id : String) (date amount : Nat) : Head String :=
  ⟨id, day date, yes date, .actual (.established amount (day date))⟩
private def receipt (id : String) (credit : Credit String) (date amount : Nat) : Receipt String String :=
  ⟨ref, id, "рубль", day date, day date, credit, amount⟩

private abbrev Matter := PerformanceAfterLiability.Matter String String (SaleAct String)
private abbrev DeliveryClaim := Claim String String (SaleAct String)
private def matter : Matter := {
  contract := ref.contract, principalDuty := ref.duty
  performance := sale.deliveryCase 10 20 .pending ⟨True, False, False⟩ (fun _ => False) False
  breach := ⟨ref, .liable⟩, failure := .total
  understood := yes 11, coversPerformance := yes 15
  file := {ref, market := {place := "Москва", currency := "рубль"}, completeThrough := day 30,
           heads := [head valueId 12 100, head delayId 18 30]}
  sanction := {ref, currency := "рубль", throughDay := 11, incident :=
    ⟨ref.duty, sale.seller, sale.buyer, .contract, fun n => if n == 11 then some 100 else none,
     fun _ => .liable⟩}
}

private def atDate (m : Matter) (date : Nat) :=
  {m with performance := {m.performance with asOf := date}}
private def status (m : Matter) (date : Nat) := (atDate m date).status (day date) (day date)
private def claim (m : Matter) : DeliveryClaim :=
  {thing := sale.item, right := .real .ownership, matter := m, arose := .exact (day 1) (day 1),
   applicable := yes 1, substituteHeads := [valueId], substitutePayments := ["за стоимость"]}
private def roster (c : DeliveryClaim) : Roster String String (SaleAct String) :=
  {thing := sale.item, debtor := sale.seller, completeThrough := day 30, initial := .debtor, claims := [c]}
private def give : Right → String → Option (SaleAct String)
  | .real .ownership, item => some (.transferOwnership item)
  | _, _ => none
private def outcome (c : DeliveryClaim) (date : Nat) := (roster c).assess ref give (day date) (day date)
private def money (c : DeliveryClaim) (date : Nat) :=
  ((roster c).money ref (day date) (day date) Prod.mk).map (·.damages)

/- 1. День 15: зачтена полная стоимость. День 18: возникли отдельные расходы.
Реестр, доказательства и полученный платёж одинаковы на обоих срезах. -/
private def compensated : Matter :=
  {matter with file := {matter.file with receipts := [receipt "за стоимость" .paidDamages 15 100]}}

theorem laterLossKeepsOnlyMonetaryClaim :
    status compensated 15 = .ok (.released .compensation) ∧
    (atDate compensated 15).status (day 15) (day 20) = .ok (.released .compensation) ∧
    outcome (claim compensated) 15 = .ok .released ∧
    status compensated 18 = .ok (.released .compensation) ∧
    money (claim compensated) 15 = .ok 0 ∧ money (claim compensated) 18 = .ok 30 ∧
    ¬ (roster (claim compensated)).MayObtain (claim compensated) give (day 18) (day 18) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rintro ⟨_, ⟨holder, preferred⟩, _⟩
  have released : outcome (claim compensated) 18 = .ok .released := rfl
  change outcome (claim compensated) 18 = .ok (.preferred holder) at preferred
  rw [released] at preferred
  cases preferred

private def alreadyIncurred : Matter := {compensated with file := {compensated.file with
  heads := [head valueId 12 100, head delayId 14 30]}}
private def partialPayment : Matter := {compensated with file := {compensated.file with
  receipts := [receipt "за стоимость" .paidDamages 15 99]}}

theorem allLossesDueAtPaymentMustBeCovered :
    status alreadyIncurred 18 = .ok .retained ∧
    status partialPayment 18 = .ok .retained ∧
    status {compensated with coversPerformance := yes 20} 20 = .ok .retained ∧
    status {compensated with coversPerformance := yes 20, coverageFrom := some (day 15)} 20 =
      .ok (.released .compensation) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem historicalPaymentNeedsConsistentEvidence :
    status {compensated with coversPerformance := yes 17} 18 = .ok (.released .compensation) ∧
    status {compensated with file := {compensated.file with
      receipts := receipt "за стоимость" .paidDamages 18 99 :: compensated.file.receipts}} 18 =
        .error (.damages (.conflictingEntry "за стоимость")) := by
  exact ⟨rfl, rfl⟩

/- 2. После просрочки цель передачи отпала. В день 15 должник получил
действительный отказ. Полнота денежного реестра подтверждена по день 16. -/
private def refused : Matter :=
  {matter with
    failure := .improper
    refusal := some ⟨⟨ref.contract, ref.duty⟩, sale.buyer, sale.seller, day 15, yes 15, yes 14⟩
    file := {matter.file with completeThrough := day 16, heads := []}}

theorem provenRefusalSurvivesMoneyHorizon :
    status refused 16 = .ok (.released .refusal) ∧
    status refused 17 = .ok (.released .refusal) ∧
    status {refused with refusal := none} 17 = .error .incomplete ∧
    status {refused with file := {refused.file with completeThrough := day 17}} 17 =
      .ok (.released .refusal) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/- 3. Кредитор получил станок на день 19. Возражение продавца относилось
исключительно к стоимости станка и было отклонено. -/
private def delivered : Matter :=
  {matter with failure := .improper, performance :=
    sale.deliveryCase 10 20 (.fulfilled ⟨19, true⟩) ⟨True, False, False⟩ (fun _ => False) False}
private def valueReview : CreditorConduct.Review String String :=
  {ref, id := "возражение о стоимости", currency := "рубль", target := .head valueId,
   throughTime := day 14, evidenceClosed := some (day 15),
   reasons := [.increasedLoss (.decided false (day 14)) (yes 14)]}
private def reviewed : Matter :=
  {delivered with file := {delivered.file with creditorConduct := [valueReview]}}

theorem unrelatedReviewKeepsDelayLoss :
    valueReview.power (day 20) = .noGround ∧
    valueReview.deduction ref "рубль" (day 20) (day 20) 100 0 = .ok 0 ∧
    outcome (claim reviewed) 20 = .ok .alreadyDelivered ∧
    money (claim delivered) 20 = .ok 30 ∧
    money (claim reviewed) 20 = .ok 30 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def delayReview : CreditorConduct.Review String String :=
  {valueReview with
    id := "снижение расходов", target := .head delayId, throughTime := day 18
    evidenceClosed := some (day 19), reasons := [.increasedLoss (yes 18) (yes 18)]
    order := some ⟨30, 20, day 19⟩}

theorem relevantReviewStillReducesDelayLoss :
    money (claim {reviewed with file := {reviewed.file with creditorConduct := [valueReview, delayReview]}}) 20 =
      .ok 20 := rfl

/- 4. Станок передан с опозданием. Исключительный штраф за это нарушение
уплачен. Обе функции получают одно дело с тем же штрафом и тем же условием. -/
private def exclusive : Matter :=
  {delivered with
    lossRule := some ⟨ref, .agreement "только штраф за задержку", .exclusive, yes 1⟩
    sanction := {delivered.sanction with
      clause := some {debtId := ref.duty, form := .signedDocument, agreedForThisBreach := true,
                      tariff := {fine := 10}}}
    file := {delivered.file with
      heads := [head delayId 18 30]
      receipts := [receipt "штраф за задержку" .paidPenalty 19 10]}}

private def exclusiveClaim : DeliveryClaim := {claim exclusive with substituteHeads := []}
private def balances (m : Matter) :=
  PenaltyRecovery.assess m.file (some m.breach) m.sanction m.lossRule ⟨day 30, []⟩ (day 20) (day 20)

theorem deliveryMoneyHonorsExclusivePenalty :
    outcome exclusiveClaim 20 = .ok .alreadyDelivered ∧
    balances exclusive = .ok (.payable (.ok 0) (.ok 0)) ∧
    money exclusiveClaim 20 = .ok 0 := by
  exact ⟨rfl, rfl, rfl⟩

private def penaltyClaim (kind : PenaltyRecovery.Kind) : DeliveryClaim :=
  {exclusiveClaim with matter := {exclusive with
    lossRule := some ⟨ref, .agreement "условие о штрафе", kind, yes 1⟩
    file := {exclusive.file with receipts := []}}}
private def sums (c : DeliveryClaim) :=
  ((roster c).money ref (day 20) (day 20) Prod.mk).map (fun a => (a.penalty, a.damages))
private def chosen (remedy : PenaltyRecovery.Remedy) : DeliveryClaim :=
  let c := penaltyClaim .alternative
  {c with matter := {c.matter with
    lossChoices := some ⟨day 30, [⟨ref, sale.buyer, remedy, day 16, yes 16⟩]⟩}}

theorem deliveryUsesAgreedPenaltyRule :
    sums (penaltyClaim .offset) = .ok (10, 20) ∧
    sums (penaltyClaim .cumulative) = .ok (10, 30) ∧
    sums (penaltyClaim .exclusive) = .ok (10, 0) ∧
    sums (penaltyClaim .alternative) = .error (.damages .electionEvidence) ∧
    sums (chosen .penalty) = .ok (10, 0) ∧ sums (chosen .damages) = .ok (0, 30) := by
  repeat' first | apply And.intro | rfl

/-- В деле сохранён только готовый судебный расчёт зачётной неустойки 10.
Из стоимости станка 100 оставшиеся 90 погашены как убытки. -/
private def filed : Matter := {compensated with file := {compensated.file with
  penalty := some ⟨ref, "рубль", .offset, ⟨10, 10, 10⟩, day 11, day 12⟩
  receipts := [receipt "за стоимость" .paidDamages 15 90, receipt "штраф" .paidPenalty 15 10]}}

theorem filedAwardAlsoPreservesSettlement :
    status filed 18 = .ok (.released .compensation) ∧ money (claim filed) 18 = .ok 30 := by
  exact ⟨rfl, rfl⟩

/-- Контроль по п. 1 ст. 396. Деньгами погашены только потери от задержки. -/
private def delayPaid : Matter :=
  {matter with
    failure := .improper
    file := {matter.file with
      heads := [head delayId 18 30]
      receipts := [receipt "за задержку" .paidDamages 19 30]}}

theorem ordinaryDelayPaymentKeepsDelivery :
    delayPaid.MayDemand (day 20) (day 20) sale.buyer sale.seller (.perform (.transferOwnership sale.item)) := by
  refine ⟨.retained, rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨by decide, trivial⟩, ?_⟩
  rintro ⟨_, impossible⟩
  exact impossible

end Obligations.Audit.InKindDamages
