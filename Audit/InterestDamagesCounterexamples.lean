import Obligations.DelayMoney

/-! Регрессионные проверки по аудиту ревизии 8a86cb2. Числа и ставки учебные. В тройках указаны
проценты по ст. 395, неустойка, дополнительные убытки. -/
namespace Audit.InterestDamages

open Obligations Obligations.Damages Damages.DefaultInterest
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)

private def close (day : Nat) : Moment := ⟨day,24⟩
private def yes := Evidence.decided true (close 0)
private def debt (paidOn : Nat) : Security.Installments String String :=
  ⟨"цена","покупатель","продавец",0,100000,[⟨1,100000⟩],by decide,[⟨paidOn,100000⟩]⟩

-- Дни примера лежат внутри одного периода ставок и одного обычного года.
private def account (paidOn bps : Nat) : Account String String :=
  let rates : Rates String := {
    depositsFrom := 0, keyFrom := 100, ruble := "рубль", year := fun _ => .common,
    deposits := fun _ _ _ => some (.whole bps), keyRate := fun _ => none }
  ofInstallments "продажа" "задержка цены" "рубль" "округ" (debt paidOn) 2 (close 7) rates
    (fun _ => .liable)
private def oneDay := account 2 1460
private def losses (a : Account String String) : File String String :=
  { ref := a.ref, market := {place := "склад", currency := a.currency}, completeThrough := close 7,
    heads := [⟨"потеря",close 2,.decided true (close 2),.actual (.established 100 (close 2))⟩] }
private def payment (credit : Credit String) (n : Nat) : Receipt String String :=
  ⟨oneDay.ref,"платёж",oneDay.currency,close 3,close 3,credit,n⟩
private def paid (credit : Credit String) (n : Nat) :=
  {losses oneDay with receipts := [payment credit n]}
private def viaClaims (f : File String String) :=
  (oneDay.claims f (close 4) (close 7)).map (fun c => (c.interest,c.damages))
private def viaRecovery (a : Account String String) (f : File String String)
    (terms : PenaltyTerms String String := {}) (pricing : Pricing String String := {}) (cut := 4) :=
  a.recovery f terms pricing (close cut) (close 7)
private def result (interest penalty damages : Nat) : Except (DefaultInterest.Issue String) (Recovery (Balance String)) :=
  .ok (.settled ⟨.ok interest,.payable (.ok penalty) (.ok damages)⟩)

/-- Платёж за тот же эпизод. После полного возмещения убытков 100
оба расчёта показывают нулевой остаток процентов. -/
theorem interestAfterDamagesPaid :
    viaClaims (losses oneDay) = .ok (.ok 40,.ok 60) ∧
    viaRecovery oneDay (losses oneDay) = result 40 0 60 ∧
    viaClaims (paid .paidDamages 80) = .ok (.ok 20,.ok 0) ∧
    viaRecovery oneDay (paid .paidDamages 80) = result 20 0 0 ∧
    viaClaims (paid .paidDamages 100) = .ok (.ok 0,.ok 0) ∧
    viaRecovery oneDay (paid .paidDamages 100) = result 0 0 0 ∧
    viaRecovery oneDay (paid .paidInterest395 40) = result 0 0 60 := by
  repeat' first | apply And.intro | rfl

/-- Отнесённые к одному эпизоду деньги учитываются один раз, в том числе
после применения предела убытков и при повторе той же проводки. -/
theorem receiptsAndDamageCap :
    let i := {payment .paidInterest395 10 with id := "проценты"}
    let d := payment .paidDamages 55
    let f := {losses oneDay with limit := .byLaw 30, receipts := [d,i,d]}
    viaRecovery oneDay f = result 5 0 0 ∧ viaClaims f = .ok (.ok 5,.ok 0) ∧
      viaRecovery oneDay (paid .paidInterest395 50) = result 0 0 50 ∧
      viaClaims (paid .paidInterest395 50) = .ok (.ok 0,.ok 50) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def delayed := account 4 365
private def clearDays : Delay.Case String String :=
  {schedule := Delay.Schedule.ofInstallments "продажа" "задержка цены" (debt 4) 2 (close 7)}
private def blocked : Delay.Case String String :=
  let barrier : Delay.Barrier String String := {
    ref := delayed.ref, id := "нет реквизитов", actor := delayed.ref.creditor, receivesAs := .creditor,
    part := clearDays.whole, starts := ⟨3,0⟩, ends := some (⟨4,0⟩,yes), established := yes,
    ground := .missingAct (.agreement "перевод") yes yes, otherwiseAble := yes, preventsPerformance := yes }
  {clearDays with barriers := [barrier]}
private def twoSanctions : PenaltyTerms String String := {
  clause := some {
    debtId := delayed.ref.duty, form := .signedDocument,
    agreedForThisBreach := true, tariff := {dailyBps := 2}}
  relation := some ⟨delayed.ref,.agreement "проценты и пеня",.together,yes⟩ }

private def combined (c : Delay.Case String String) (f := losses delayed) := do
  let a ← c.bindAccount delayed
  viaRecovery a f twoSanctions

private def separately (c : Delay.Case String String) := do
  let a ← c.bindAccount delayed
  let i ← a.accrued (close 4) (close 7)
  let incident ← (c.penaltyIncident delayed.incident (close 4) (close 7)).mapError DefaultInterest.Issue.damages
  let p ← (incident.accrued none twoSanctions.clause ⟨2,some 4⟩ 4).mapError
    (fun _ => DefaultInterest.Issue.penaltyTerms (Key := String))
  return (i.amount,p.map Penalty.Accrued.amount)

/-- За третий день должнику препятствовал кредитор. Отдельные расчёты
и общий расчёт исключают этот день из обеих санкций. -/
theorem creditorDelayExcludesBothSanctions :
    separately clearDays = .ok (30,some 60) ∧
    combined clearDays = result 30 60 10 ∧
    separately blocked = .ok (20,some 40) ∧
    combined blocked = result 20 40 40 ∧
    combined blocked {losses delayed with heads := []} = result 20 40 0 := by
  repeat' first | apply And.intro | rfl

private def payableAmounts (r : Except (DefaultInterest.Issue String) (Recovery (Balance String))) :=
  match r with
  | .ok (.settled ⟨.ok i,.payable (.ok p) (.ok d)⟩) => some (i,p,d)
  | _ => none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem partialBarrierAndJointPayments :
    let half : Delay.Case String String := {blocked with barriers := blocked.barriers.map fun (b : Delay.Barrier String String) => {b with part := ⟨0,50000⟩}}
    let d := payment .paidDamages 80
    let p := {payment .paidPenalty 15 with id := "пеня"}
    let i := {payment .paidInterest395 5 with id := "проценты"}
    (separately half).toOption = some (25,some 50) ∧ payableAmounts (combined half) = some (25,50,25) ∧
      payableAmounts (combined blocked {(losses delayed) with receipts := [d]}) = some (20,0,0) ∧
      payableAmounts (combined blocked {(losses delayed) with receipts := [d,p,i,d]}) = some (0,0,0) := by
  repeat' first | rfl | constructor

private def capitalization (a : Account String String) (business : Evidence) : CompoundTerms String String :=
  { ref := a.ref, basis := .agreement "капитализация" business, applicable := yes,
    dueAtClose := fun day => day == 5, onOverdueInterest := fun _ => .liable }

/-- Начисление за второй день предшествует первому сроку уплаты процентов.
Обе квалификации дают 40 и 60. Эти суммы известны и до разрешения
вопроса о допустимости условия. -/
theorem pendingCapitalizationBeforeFirstMaturity :
    let run := fun status => viaRecovery oneDay (losses oneDay) {}
      {compound := some (capitalization oneDay status)} 2
    run yes = result 40 0 60 ∧
      run (.decided false (close 0)) = result 40 0 60 ∧
      run .pending = result 40 0 60 := by
  exact ⟨rfl,rfl,rfl⟩

/-- После уплаты основного долга и полного возмещения убытков договорная
капитализация не возобновляет погашенный долг по процентам. -/
theorem dischargedInterestDoesNotCompound :
    let a := account 2 365000
    let t := {capitalization a yes with dueAtClose := fun _ => true}
    let f := {losses a with
      heads := [⟨"ущерб", close 2, yes, .actual (.established 20000 (close 2))⟩],
      receipts := [{payment .paidDamages 20000 with when := close 2, known := close 2}]}
    (a.price f {compound := some t} (close 3) (close 7)).toOption.map Priced.awarded = some 10000 ∧
      payableAmounts (viaRecovery a f {} {compound := some t} 3) = some (0,0,0) := by
  repeat' first | rfl | constructor

private def specialStatute : Account String String :=
  {account 2 365 with special := some (.statute "специальная ставка",fun _ => some 1460)}
private def review : InterestReview String String := {
  ref := specialStatute.ref, currency := specialStatute.currency,
  through := close 2, known := close 6, onDebtorMotion := true,
  clearlyDisproportionate := true, awarded := 10, compoundFloor := some .principal }
private def grossAndAwarded (pricing : Pricing String String) :=
  (specialStatute.price (losses specialStatute) pricing (close 2) (close 7)).map
    (fun p => (p.accrued.amount,p.awarded))

/-- Все 40 начислены по специальной законной ставке на основной долг.
Договорное условие о капитализации в этом периоде даёт нулевую прибавку. -/
theorem dormantClausePreservesStatutoryInterest :
    let compound := some (capitalization specialStatute yes)
    grossAndAwarded {} = .ok (40,40) ∧
      grossAndAwarded {compound} = .ok (40,40) ∧
      grossAndAwarded {review := some review} = .error .invalidReduction ∧
      grossAndAwarded {compound, review := some review} = .error .invalidReduction ∧
      viaRecovery specialStatute (losses specialStatute) {} {compound} 2 = result 40 0 60 ∧
      viaRecovery specialStatute (losses specialStatute) {} {compound,review := some review} 2 =
        .ok (.settled ⟨.error .invalidReduction,.payable (.ok 0) (.error .invalidReduction)⟩) := by
  repeat' first | apply And.intro | rfl

/-- В смешанной сумме 20 000 начислено по специальному закону, а 1000
добавило соглашение о сложных процентах. Суд может снизить только добавку. -/
theorem activeClauseProtectsStatutoryPrincipal :
    let a := {account 3 365 with special := some (.statute "особая ставка",fun _ => some 365000)}
    let t := {capitalization a yes with dueAtClose := fun _ => true}
    let award := fun n => (a.price (losses a)
      {compound := some t, review := some {review with through := close 3, awarded := n}}
      (close 3) (close 7)).map Priced.awarded
    award 20500 = .ok 20500 ∧ award 20000 = .ok 20000 ∧ award 19999 = .error (.belowFloor 20000) := by
  exact ⟨rfl,rfl,rfl⟩

/-- Начальный день — после срока платежа, день платежа включён. Более
короткий срок начисления уменьшает проценты и увеличивает непокрытые убытки. -/
theorem paymentDayAndShorterPeriod :
    viaRecovery delayed (losses delayed) = result 30 0 70 ∧
    viaRecovery {delayed with shorterThrough := some 3} (losses delayed) = result 20 0 80 := by
  exact ⟨rfl,rfl⟩

/-- При совместном взыскании общий долг 94 состоит из 30 процентов,
60 пени и 4 убытков в пределах установленной меры. -/
private def cappedPayments :=
  let capped := {(losses delayed) with limit := .byLaw 4}
  let i := payment .paidInterest395 35
  let p := payment .paidPenalty 70
  [payableAmounts (combined clearDays capped),
   payableAmounts (combined clearDays {capped with receipts := [i,i]}),
   payableAmounts (combined clearDays {capped with receipts := [p]})]

#guard cappedPayments == [some (30,60,4),some (0,59,0),some (24,0,0)]

private def datedBalances :=
  let i := payment .paidInterest395 45
  let d := {payment .paidDamages 2 with id := "убытки",when := close 4,known := close 4}
  let f := {(losses oneDay) with limit := .byLaw 4,receipts := [i,d,i]}
  [2,3,4].map (fun day => payableAmounts (viaRecovery oneDay f twoSanctions {} day))

#guard datedBalances == [some (40,20,4),some (0,19,0),some (0,17,0)]

end Audit.InterestDamages
