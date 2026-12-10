import Obligations.FacultativeTiming
import Obligations.ChoiceConsequences

/-! Казусы к §§ 16–17. Станок и денежное исполнение входят в одно условие.
Срок, правовые роли, предоставление денег и порядок начисления заданы для примеров. -/

namespace Obligations.ChoiceExamples
open ChoiceOfPerformance ChoiceTiming ChoiceSettlement FacultativeTiming ChoiceConsequences PerformanceTerm

private inductive Act where
  | machine | pay (kopecks : Nat)
  deriving DecidableEq

private def machine : Content Act := .perform .machine
private def cash : Content Act := .perform (.pay 3650000)
private def pair : Facultative (Content Act) := ⟨machine, cash, by decide⟩
private def agreement (who : Holder) : AlternativeDuty String Act :=
  ⟨"должник", "кредитор", { asTwoAlternatives pair with holder := who }⟩
private instance (who : Holder) : DecidablePred (agreement who).terms.available := fun p => by
  change Decidable (p = machine ∨ p = cash)
  infer_instance

private def cal : Calendar := ⟨[10, 11]⟩
private def due : Term := .fixed ⟨10, 10, by decide⟩
private def deadline : Deadline (agreement .debtor).terms.holder := .byPerformanceTerm due
private def statement (who : Holder) (d : Nat) (selected : Content Act) : Event (Content Act) :=
  ⟨.notice who (.received d), selected⟩
private def history := [statement .creditor 12 machine, statement .creditor 13 cash,
  statement .debtor 14 machine, statement .creditor 15 machine]
private def determination (asOf : Nat) (events := history) :=
  determinedAsOf (agreement .debtor) deadline cal 1 asOf events
private def view (d : Determined String Act) := (d.duty.content, d.formedOn, d.selectedOn)

/-- Последний день — 12 после переноса. Требование кредитора в этот день
ещё не фиксирует предмет. Заявление должника, доставленное в день 12,
успевает. Расположение более поздних дней в списке не влияет на выбор. -/
example :
    (determination 12).map view = none ∧
    (determination 13).map view = some (cash, 1, 13) ∧
    (determination 15).map view = some (cash, 1, 13) ∧
    (determination 15 (history ++ [statement .debtor 12 machine])).map view = some (machine, 1, 12) ∧
    (determination 15 [⟨.notice .debtor .undelivered, machine⟩, statement .creditor 13 cash]).map view =
      some (cash, 1, 13) := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def request : Request := ⟨2, .deemedDelivered 3, by intro d h; cases h; decide, generalDemand⟩

example :
    let restricted : Deadline (agreement .debtor).terms.holder := .onlyDuring (.fixed ⟨8,10,by decide⟩)
    let attempts := [statement .debtor 7 machine, statement .debtor 8 cash]
    (determinedAsOf (agreement .debtor) restricted cal 1 7 attempts).map view = none ∧
    (determinedAsOf (agreement .debtor) restricted cal 1 13 attempts).map view = some (cash, 1, 8) := by
  exact ⟨rfl, rfl⟩
private def unasked : Request := ⟨2, .undelivered, by simp [UnilateralExercise.Delivery.day], generalDemand⟩
private def debtorActs : List (Event (Content Act)) :=
  [⟨.byPerformance 12, machine⟩, statement .debtor 13 machine, ⟨.byPerformance 13, cash⟩]
private def thirdView (r : Request) (asOf : Nat) (events := debtorActs) :=
  (determinedAsOf (agreement .thirdParty) (.thirdPartyInstructions r) cal 1 asOf events).map view

example :
    request.phase cal 2 = .originalHolder ∧ request.phase cal 3 = .awaitingReply ∧
    request.phase cal 12 = .awaitingReply ∧ request.phase cal 13 = .successor ∧
    thirdView request 12 = none ∧ thirdView request 13 = some (cash, 1, 13) ∧
    thirdView unasked 13 = none ∧
    thirdView request 13 (debtorActs ++ [statement .thirdParty 11 machine]) = some (machine, 1, 11) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example :
    let protect := protectedForMissingDirections (agreement .thirdParty).terms
      (.thirdPartyInstructions unasked) cal 1 13
    let fixedLimit : Deadline (agreement .creditor).terms.holder := .prescribed due
    protect [] true = true ∧ protect [statement .thirdParty 11 machine] true = false ∧
    protect [] false = false ∧ fixedLimit.holderOn cal 12 = .creditor ∧
    fixedLimit.holderOn cal 13 = .debtor ∧
    (determinedAsOf (agreement .creditor) fixedLimit cal 1 13 debtorActs).map view =
      some (cash, 1, 13) := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example :
    let alternative := MayDemandAfterInaction pair .severalPerformances deadline due cal 13
    let facultative := MayDemandAfterInaction pair .principalWithSubstitute deadline due cal 13
    let ordinary := MayDemandAfterInaction pair .onePerformanceWithRemedies deadline due cal 13
    alternative cash ∧ facultative machine ∧ ¬facultative cash ∧ ¬ordinary cash := by
  have late : ∃ w, due.schedule cal 13 = .determined w ∧ w.last < 13 :=
    ⟨⟨10, 12, by decide⟩, rfl, by decide⟩
  exact ⟨⟨late, rfl, .afterDeadline (Or.inr rfl)⟩, ⟨late, rfl, rfl⟩,
    cannotCompelSubstitute pair deadline due cal 13, fun h => pair.distinct h.2.symm⟩

private def replacement (paid : Bool) : SubstituteTender (Content Act) :=
  ⟨cash, 14, if paid then some 15 else none, by
    intro d h; cases paid <;> simp_all <;> omega⟩

example :
    let proposed := replacement false
    let fulfilled := replacement true
    let duty := datedMain "должник" "кредитор" pair 4 12 true .pending fulfilled
    MustTakeAt pair 4 12 true .pending proposed 14 ∧
    (datedMain "должник" "кредитор" pair 4 12 true .pending proposed).DueAndOutstanding 15 ∧
    duty.DueAndOutstanding 14 ∧ ¬ duty.DueAndOutstanding 15 ∧
    mayTender pair 4 12 false .pending fulfilled = false ∧
    mayTender pair 16 12 true .pending fulfilled = false ∧
    mayTender pair 4 12 true (.fulfilled ⟨13,true⟩) fulfilled = false := by
  exact ⟨⟨by decide, rfl, rfl, rfl⟩, ⟨by decide, trivial⟩, ⟨by decide, (by decide : 14 < 15)⟩,
    fun h => (Nat.lt_irrefl 15 h.2), rfl, rfl, rfl⟩

/-- Если денежным вариантом служит возврат займа, деньги выданы в день 1.
В обычном году 10 % от 36 500 рублей дают 10 рублей за день. По условию
проценты причитаются к дню 13. Ранее должник ничего не уплачивал. -/
private def loan (fundedOn : Nat) : LoanTerms Act :=
  ⟨cash, fundedOn, fun _ => 3650000, fun _ => 1000, fun _ => .common⟩
private def interest (asOf fundedOn : Nat) (events := history) : Option Nat := do
  let d ← determination asOf events
  let amount ← (← (loanInterest d (loan fundedOn) asOf).toOption)
  (amount.quote .one .exact).toOption

example :
    let afterPayment := (interest 13 1).map fun i =>
      let debt : PaymentComponents.Debt := ⟨0, i, 3650000, 0⟩
      let left := (debt.settle 3000000).remaining
      (left.useInterest, Money.paymentDuty "должник" "кредитор" Act.pay left.principal)
    interest 12 1 = none ∧ interest 13 1 = some 12000 ∧ interest 13 4 = some 9000 ∧
    interest 13 1 [statement .debtor 12 machine] = none ∧
    afterPayment = some (0, some ⟨"должник", "кредитор", .perform (.pay 662000)⟩) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

example :
    beforeChoice .thirdParty .neither = some .remainingPerformance ∧
    beforeChoice .creditor .debtor = some .remainingOrLosses ∧
    beforeChoice .debtor .creditor = some .released ∧
    beforeChoice .thirdParty .creditor = none ∧
    demand .remainingOrLosses "должник" "кредитор" cash .damagesForLostPerformance
      (some 150000) Act.pay = some ⟨"должник", "кредитор", .perform (.pay 150000)⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

example :
    let loss := fun d events => assessLoss (agreement .debtor).terms deadline cal 1 d events
      machine cash pair.distinct (fun _ => Iff.rfl) .debtor
    loss 12 [] = .beforeElection (some .remainingPerformance) ∧
    loss 13 [] = .beforeElection (some .remainingOrLosses) ∧
    loss 13 [statement .debtor 12 cash] = .selectedPerformanceUnaffected ∧
    loss 13 [statement .debtor 12 machine] = .selectedPerformanceLost := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Obligations.ChoiceExamples
