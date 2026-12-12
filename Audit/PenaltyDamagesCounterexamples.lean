import Obligations.PenaltyRecovery
import Obligations.CoverDamages

/-! Регрессионные проверки по четырём контрпримерам к ревизии 0436be6.
Пары сумм в этом файле записаны в порядке (неустойка, убытки). -/
namespace Audit.PenaltyDamages

open Obligations Obligations.Damages Damages.PenaltyRecovery
open Surety (Moment)

private def day (n : Nat) : Moment := ⟨n, 0⟩
private def yes (n : Nat) := ClaimTransfer.Statutory.Evidence.decided true (day n)
private def ref : Ref String String :=
  ⟨"поставка", "товар", "просрочка", "продавец", "покупатель", day 1⟩
private def incident (responsible : Nat → Penalty.Liability) : Penalty.Incident String String :=
  ⟨ref.duty, ref.debtor, ref.creditor, .contract,
   fun n => if n == 1 || n == 2 then some 1000 else none, responsible⟩
private def breach (i : Penalty.Incident String String) :=
  ofIncident ref.contract ref.episode i ref.occurred
private def fileWith (heads : List (Head String)) : File String String :=
  { ref, market := { place := "склад", currency := "рубль" }, heads, completeThrough := day 5 }
private def harm (value : Amount String) : Head String :=
  ⟨"ущерб", day 2, yes 2, .actual value⟩
private def clause (tariff : Penalty.Tariff) : Penalty.Clause String :=
  { debtId := ref.duty, form := .signedDocument, agreedForThisBreach := true, tariff }
private def accrual (i : Penalty.Incident String String) (tariff : Penalty.Tariff) :
    Accrual String String :=
  { ref, currency := "рубль", incident := i, clause := some (clause tariff), throughDay := 2 }
private def balances (f : File String String) (a : Accrual String String) (kind : Kind) :=
  assess f (breach a.incident) a (some ⟨ref, .agreement "условие", kind, yes 1⟩)
    ⟨day 5, []⟩ (day 5) (day 5)
private def both (p d : Nat) : Except (Issue String) (Balances String) :=
  .ok (.payable (.ok p) (.ok d))

private def liable := incident (fun _ => .liable)
private def fine := accrual liable { fine := 40 }
private def priorDamages (n : Nat) : Receipt String String :=
  ⟨ref, "возмещение", "рубль", day 3, day 3, .paidDamages, n⟩
private def afterPayment (n : Nat) :=
  { fileWith [harm (.established 100 (day 2))] with receipts := [priorDamages n] }
private def recordedFine (rule : Penalty.DamagesRule) : PenaltyAward String String :=
  ⟨ref, "рубль", rule, ⟨40, 40, 40⟩, day 2, day 4⟩
private def awardAmounts (f : File String String) (i := liable) :=
  (f.award (breach i) (day 5) (day 5) Prod.mk).map (fun a => (a.penalty, a.damages))

/-- При зачётном штрафе общая сумма требований до платежа равна 100.
После зачтённого возмещения всех 100 оба способа расчёта дают нулевой остаток. -/
theorem offsetAfterDamagesPaid :
    balances (afterPayment 0) fine .offset = both 40 60 ∧
    balances (afterPayment 80) fine .offset = both 20 0 ∧
    balances (afterPayment 100) fine .offset = both 0 0 ∧
    awardAmounts { afterPayment 80 with penalty := some (recordedFine .offset) } = .ok (20, 0) ∧
    awardAmounts { afterPayment 100 with penalty := some (recordedFine .offset) } = .ok (0, 0) ∧
    balances (afterPayment 100) fine .cumulative = both 40 0 := by
  repeat' first | apply And.intro | rfl

/-- В расчёт входят законный предел убытков и платежи по обеим статьям.
Повтор выписки и порядок записей не меняют остатки. -/
theorem offsetWithCapAndTwoReceipts :
    let paidP := {priorDamages 10 with id := "неустойка", credit := .paidPenalty}
    let paidD := priorDamages 35
    let f := {afterPayment 0 with receipts := [paidP,paidD,paidD], limit := .byLaw 30}
    balances f fine .offset = both 25 0 ∧
      awardAmounts {f with penalty := some (recordedFine .offset), receipts := [paidD,paidP]} = .ok (25,0) ∧
      balances {afterPayment 0 with receipts := [{paidP with amount := 50}]} fine .offset = both 0 50 := by
  exact ⟨rfl,rfl,rfl⟩

private def pendingLoss := fileWith [harm (.judicial none)]

/-- При исключительной неустойке отдельное требование об убытках исключено.
Оба способа расчёта возвращают штраф до судебной оценки ущерба. -/
theorem exclusiveFineNeedsNoLossEstimate :
    balances pendingLoss fine .exclusive = both 40 0 ∧
    awardAmounts { pendingLoss with penalty := some (recordedFine .exclusive) } =
      .ok (40, 0) ∧
    balances pendingLoss fine .offset = .ok (.payable (.ok 40) (.error (.estimateRequired "ущерб"))) ∧
    awardAmounts { pendingLoss with penalty := some {recordedFine .exclusive with currency := "евро"} } =
      .error .scope ∧
    awardAmounts { pendingLoss with heads := [], penalty := some (recordedFine .exclusive) } =
      .ok (40, 0) := by
  repeat' first | apply And.intro | rfl

private def mixed := incident (fun n => if n == 1 then .excused else .liable)
private def rate : Penalty.Tariff := { dailyBps := 100 }
private def accruedTwoDays (i : Penalty.Incident String String) :=
  (i.accrued none (some (clause rate)) ⟨1, some 2⟩ 2).map (Option.map Penalty.Accrued.amount)

/-- При базе 1000 и ставке 1% освобождение только за первый день оставляет
10 за второй. Полное освобождение за эпизод по-прежнему исключает обе выплаты. -/
theorem firstDayExcusePreservesLaterPenalty :
    accruedTwoDays liable = .ok (some 20) ∧
    balances (fileWith []) (accrual liable rate) .offset = both 20 0 ∧
    accruedTwoDays mixed = .ok (some 10) ∧
    balances (fileWith []) (accrual mixed rate) .offset = both 10 0 ∧
    balances (fileWith []) (accrual (incident (fun _ => .excused)) rate) .offset = both 0 0 ∧
    assess (fileWith []) (some ⟨ref,.excused⟩) (accrual mixed rate) none ⟨day 5,[]⟩
      (day 5) (day 5) = both 0 0 := by
  repeat' first | apply And.intro | rfl

/-- Вывод по убыткам от датированного нарушения не переносится на другие дни пени. -/
theorem separateDailyPenaltyFromDatedDamages :
    let f := fileWith [harm (.established 100 (day 2))]
    let d := {recordedFine .offset with decision := ⟨10,10,10⟩}
    balances f (accrual mixed rate) .offset = both 10 0 ∧
      awardAmounts {f with penalty := some d} mixed = .ok (10,0) ∧
      awardAmounts {f with penalty := some {d with accruedThrough := day 1}} mixed = .ok (0,0) ∧
      balances (fileWith []) (accrual (incident (fun n => if n == 1 then .unknown else .liable)) rate)
        .exclusive = .ok (.payable (.error .penaltyEvidence) (.ok 0)) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def ending : Cover.Ending String String := ⟨ref, day 2, day 2, yes 2⟩
private def lot : Cover.Lot String := ⟨"товар", "склад", "рубль", 1, 100, .buy⟩
private def replacement : Cover.Deal String String :=
  ⟨ref, "замена", ref.creditor, "новый продавец", day 3, day 3,
   yes 3, yes 3, lot.item, lot.currency, 1, 110⟩
private def prices (deals : List (Cover.Deal String String)) : Cover.Prices String String :=
  { completeThrough := day 5, deals,
    spots := [⟨lot.item, lot.place, lot.currency, day 2, day 2, 170⟩] }
private def coverAward (deals : List (Cover.Deal String String)) (method : Cover.Method) :=
  (Cover.award (fileWith []) ⟨ref, .liable⟩ "разница цен" ending lot
    (prices deals) method (day 5) (day 5) Prod.mk).map Award.damages

/-- Один и тот же товар полностью куплен взамен за 110 при договорной цене 100.
Текущая цена 170 применяется к лоту при отсутствии замены. -/
theorem fullReplacementDeterminesLoss :
    coverAward [replacement] (.deals true) = .ok 10 ∧
    coverAward [replacement] .current = .error .replacementExists ∧
    coverAward [] .current = .ok 70 := by
  repeat' first | apply And.intro | rfl

/-- Из двух единиц одна куплена взамен. За неё разница 10, за вторую по
рынку — 70. Неизвестная замена требует доказательств, а будущая не входит в срез. -/
theorem partialReplacementAndEvidence :
    let quote := fun (p : Cover.Prices String String) method cut =>
      (Cover.difference ⟨ref,.liable⟩ ending {lot with units := 2} p method cut (day 5)).map
        (fun r => (r.coveredByDeal,r.coveredByMarket,r.difference))
    quote (prices [replacement]) (.deals true) (day 5) = .ok (1,1,80) ∧
      quote (prices [replacement]) .current (day 5) = .error .replacementExists ∧
      quote (prices [replacement]) .current (day 2) = .ok (0,2,140) ∧
      quote {prices [] with completeThrough := day 2} .current (day 5) = .error .incomplete ∧
      quote (prices [{replacement with replaces := .pending}]) .current (day 5) =
        .error (.factNeeded replacement.id) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Контроль по с. 135. При снижении зачётного штрафа с 40 до 20
остаток из 100 доказанных убытков возрастает с 60 до 80. -/
theorem judicialReductionIncreasesUncoveredLoss :
    let findings : Penalty.Findings := {
      debtor := .other, motion := .reasonedFirstInstance, clearlyDisproportionate := true }
    let reduced := Penalty.decideAmount ⟨.contract, 40⟩ none findings (some 20)
    (recordedFine .offset).decision.compensation .offset 100 = ⟨40, 60⟩ ∧
      reduced.map (fun d => d.compensation .offset 100) = .ok ⟨20, 80⟩ := by
  exact ⟨rfl, rfl⟩

private def filedDecision (d : Penalty.Decision) :=
  {afterPayment 0 with penalty := some {recordedFine .offset with decision := d}}

theorem increasingFiledAmountsRejected :
    awardAmounts (filedDecision ⟨30,40,40⟩) = .error .penaltyEvidence ∧
    balances (filedDecision ⟨30,40,40⟩) fine .offset = .error .penaltyEvidence ∧
    awardAmounts (filedDecision ⟨40,30,40⟩) = .error .penaltyEvidence ∧
    balances (filedDecision ⟨40,30,40⟩) fine .offset = .error .penaltyEvidence ∧
    awardAmounts (filedDecision ⟨50,45,40⟩) = .ok (40,60) ∧
    balances (filedDecision ⟨50,45,40⟩) fine .offset = .error .penaltyEvidence :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem filedAward_period_error [DecidableEq K] [DecidableEq P]
    (file : File K P) (record : PenaltyAward K P) (b : Option (Breach K P))
    (cut asOf : Moment) (pay : K → Nat → A) (issue : Issue K)
    (filed : file.penalty = some record) (scope : record.ref = file.ref)
    (currency : record.currency = file.market.currency)
    (active : file.actionable b cut asOf (forPeriodPenalty := file.ref.occurred.day < record.accruedThrough.day) = .ok true)
    (bad : record.checkPeriod cut asOf = .error issue) :
    file.award b cut asOf pay = .error issue := by
  simp [File.award,filed,Option.any,active,scope,currency,bad,bind,Except.bind,pure,Except.pure]

/-- Нарушение произошло вторым событием дня. Меняется только момент,
по который уже рассчитана неустойка за это нарушение. -/
private def intraday (throughTime known cut asOf : Moment) :=
  let event := {ref with occurred := ⟨1,1⟩}
  let filed := {recordedFine .offset with ref := event, accruedThrough := throughTime, known}
  let f := {fileWith [] with ref := event, penalty := some filed}
  let a := {fine with ref := event, throughDay := 1}
  let b := ofIncident event.contract event.episode a.incident event.occurred
  ((f.award b cut asOf Prod.mk).map (fun r => (r.penalty,r.damages)),
    assess f b a none ⟨asOf,[]⟩ cut asOf)

theorem intradayFiledPeriod :
    intraday ⟨1,0⟩ ⟨1,2⟩ ⟨1,2⟩ ⟨1,2⟩ = (.error .chronology,.error .chronology) ∧
    intraday ⟨1,2⟩ ⟨1,1⟩ ⟨1,2⟩ ⟨1,2⟩ = (.error .chronology,.error .chronology) ∧
    intraday ⟨1,2⟩ ⟨1,3⟩ ⟨1,1⟩ ⟨1,3⟩ = (.error .penaltyEvidence,.error .penaltyEvidence) ∧
    intraday ⟨1,1⟩ ⟨1,3⟩ ⟨1,2⟩ ⟨1,2⟩ = (.error .penaltyEvidence,.error .penaltyEvidence) ∧
    intraday ⟨1,1⟩ ⟨1,3⟩ ⟨1,1⟩ ⟨1,3⟩ = (.ok (40,0),both 40 0) := ⟨rfl,rfl,rfl,rfl,rfl⟩
example : intraday ⟨1,1⟩ ⟨1,2⟩ ⟨1,2⟩ ⟨1,2⟩ = (.ok (40,0),both 40 0) := rfl

end Audit.PenaltyDamages
