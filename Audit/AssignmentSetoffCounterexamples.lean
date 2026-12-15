import Audit.AssignedPaymentReview
import Audit.DefenceNoticeCompletion
import Audit.NoticeBoundarySearch

/-! Проверки исправлений по контрпримерам к версии 91d6d71. Даты — дни одного дела, суммы — рубли.
Каждая теорема фиксирует наблюдаемое поведение публичных функций. -/
namespace Obligations.Audit.AssignmentSetoff

open Surety (Moment)
open AssignedSetoff (Basis Case Issue)

private def day (n : Nat) (order := 0) : Moment := ⟨n, order⟩
private def customer := "заказчик"
private def seller := "подрядчик"
private def fund := "фонд"
private def agent := "представитель фонда"
private def rub := Setoff.Subject.money "рубль"

private def deal : ClaimTransfer.Proposal String String := {
  id := "уступка", move := ⟨"цена", customer, seller, fund, day 6⟩
  route := .agreement true true
}

private def letter : ClaimTransfer.Notice String String := {
  deal := deal.id, right := deal.move.right, sender := seller, addressedTo := customer
  namedCreditor := fund, identifiesScope := true, form := .signedPaper
  sent := day 7, delivery := .received (day 10)
}

private abbrev Payment := ClaimTransfer.Posting String String Setoff.Subject

private def price (scope : ClaimTransfer.Portion := .amount 60000) : Case String := {
  contract := "подряд", dueDay := 4
  chain := {base := {
    claim := ⟨"цена", customer, seller, rub, 100000, true, .ordinary⟩
    opening := day 1, completeThrough := day 30, proposal := deal
    scope := {principal := scope}, notices := [letter]
  }}
}

private def paid (c : Case String) (when : Moment) (posting : Payment) : Case String :=
  let base := c.chain.base
  let row := ClaimTransfer.Entry.mk base.claim.id "платёж" when posting
  {c with chain := {c.chain with base := {base with payments := [row]}}}

private def advance (due : Nat) : Security.Installments String String :=
  ⟨"аванс", seller, customer, 3, 50000, [⟨due, 50000⟩], by simp, []⟩

private def otherBook (due : Nat) : Discharge.Book String String :=
  let schedule := Delay.Schedule.ofInstallments "возврат" "просрочка" (advance due) (due + 1) (day 30)
  {duties := [⟨{schedule}, true⟩]}

private def statement (due : Nat) : Setoff.Notice String := {
  id := "зачёт", declarant := customer, recipient := fund, delivery := .received 14
  active := Setoff.Claim.ofInstallments "возврат" "рубль" (advance due)
  passive := (price .whole).price
}

/-- В момент наступления срока временное условие для возражения уже
выполнено, а строгое условие по сроку для зачёта у Сарбаша ещё не выполнено. -/
example :
    let n := statement 12
    let amount := fun reading stamp => (otherBook 12).duties.head?.map fun d =>
      AssignedSetoff.eligible reading n d (day 3) (day 14) (some stamp)
    ClaimTransfer.Defences.survives (day 12) (some (day 12)) = true ∧
      amount .sarbash2016 (day 12) = some (.ok 0) ∧
      amount .sarbash2016 (day 12 1) = some (.ok 50000) ∧
      amount .plenum54 (day 12) = some (.ok 50000) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def suppliedBasis (s : Setoff.Notice String) : Basis String :=
  ⟨"возврат аванса", s.active.target, day 3, true⟩

/-- Две части аванса созрели в разные дни. Любая доставка спорного
письма оставляет доступными первые 10 000, названные в заявлении. -/
private def splitAdvance : Security.Installments String String :=
  ⟨"аванс", seller, customer, 3, 50000, [⟨5,20000⟩,⟨12,30000⟩], by decide, []⟩

example :
    let schedule := Delay.Schedule.ofInstallments "возврат" "просрочка" splitAdvance 13 (day 30)
    let duty : Discharge.Duty String String := ⟨{schedule},true⟩
    let book : Discharge.Book String String := {duties := [duty]}
    let active := Setoff.Claim.ofInstallments "возврат" "рубль" splitAdvance
    let n := {statement 12 with active := {active with extent := .part ⟨0,10000⟩}}
    let c := {price with chain := {price.chain with base := {price.chain.base with
      notices := [{letter with delivery := .unproved}]}}}
    let amount := AssignedSetoff.eligible .sarbash2016 n duty (day 3) (day 14)
    amount (some (day 7)) = .ok 20000 ∧ amount none = .ok 50000 ∧
      (AssignedSetoff.assess c book (suppliedBasis n) n).toOption.join.map
        (fun r => (r.applied,r.holderRemaining,r.retained)) = some (10000,50000,40000) := by
  exact ⟨rfl,rfl,rfl⟩

/-- В двух версиях одной выписки одновременно меняются проводка и исход
проверки возражения. Даты отличаются на одну отметку в пределах дня. -/
example :
    let schedule := Delay.Schedule.ofInstallments "возврат" "просрочка" splitAdvance 13 (day 30)
    let book : Discharge.Book String String := {duties := [⟨{schedule},true⟩]}
    let n := {statement 12 with active := Setoff.Claim.ofInstallments "возврат" "рубль" splitAdvance}
    let withDelivery : IndependentGuarantee.Presentation.Delivery → Case String := fun delivery => {price with chain := {price.chain with base := {price.chain.base with
      notices := [{letter with delivery}]}}}
    let allowed := fun b => (ClaimTransfer.Defences.originalNoticeWindows (withDelivery .unproved).chain
      (day 14) {}).map (fun docs => FirstNoticeRealization.possible (day 14) docs.1 docs.2 b)
    let outcome := fun t => (ClaimTransfer.Defences.survives (day 12 1) (some t),
      (AssignedSetoff.assess (withDelivery (.received t)) book (suppliedBasis n) n).toOption.join.map
        (fun r => r.applied))
    allowed (some (day 6)) = .ok false ∧ allowed (some (day 12)) = .ok true ∧
      allowed (some (day 12 1)) = .ok true ∧ allowed (some (day 15)) = .ok false ∧
      allowed none = .ok true ∧ outcome (day 12) = (false,some 20000) ∧
      outcome (day 12 1) = (true,some 50000) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def splitOutcomes (kept lost : List Moment) : Except AssignedSetoff.Issue (List (Option Nat)) := do
  let c : Case String := {price with chain := {price.chain with base := {price.chain.base with
    notices := [{letter with delivery := .unproved}]}}}
  let cut := day 14
  let schedule := Delay.Schedule.ofInstallments "возврат" "просрочка" splitAdvance 13 (day 30)
  let counter : Discharge.Duty String String := ⟨{schedule},true⟩
  let n := {statement 12 with active := Setoff.Claim.ofInstallments "возврат" "рубль" splitAdvance}
  let (some grant,duty) ← (c.snapshot cut).mapError AssignedSetoff.Issue.transfer | throw .scope
  let book : Discharge.Book String String := {duties := [duty,counter]}
  let unchanged ← (Setoff.evaluate book [] cut).mapError AssignedSetoff.Issue.history
  let docs ← (ClaimTransfer.Defences.originalNoticeWindows c.chain cut {}).mapError AssignedSetoff.Issue.notice
  let asked ← (counter.range n.active.extent).mapError AssignedSetoff.Issue.history
  let results := NoticeBoundarySearch.postings book fund unchanged asked grant.part .sarbash2016 n counter
    (day 3) cut docs.1 docs.2 kept lost
  return (results.map fun row => row.toOption.map (fun ledger => ledger.applied n.id)).eraseDups

example : splitOutcomes [] [] = .ok [some 50000,some 20000] ∧
    splitOutcomes [day 12 1] [] = .ok [some 50000] ∧
    splitOutcomes [] [day 12 1] = .ok [some 20000] ∧
    splitOutcomes [day 12 1] [day 12 1] = .ok [] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def comparedAmounts (kept lost : List Moment) :
    Except AssignedSetoff.Issue (List (Option Nat × Option Nat)) := do
  let c : Case String := {price with chain := {price.chain with base := {price.chain.base with
    notices := [{letter with delivery := .unproved}]}}}
  let cut := day 14
  let advance : Security.Installments String String :=
    ⟨"аванс",seller,customer,8,50000,[⟨9,20000⟩,⟨12,30000⟩],by decide,[]⟩
  let schedule := Delay.Schedule.ofInstallments "возврат" "просрочка" advance 13 (day 30)
  let counter : Discharge.Duty String String := ⟨{schedule},true⟩
  let n := {statement 12 with active := Setoff.Claim.ofInstallments "возврат" "рубль" advance}
  let (some grant,duty) ← (c.snapshot cut).mapError AssignedSetoff.Issue.transfer | throw .scope
  let book : Discharge.Book String String := {duties := [duty,counter]}
  let unchanged ← (Setoff.evaluate book [] cut).mapError AssignedSetoff.Issue.history
  let docs ← (ClaimTransfer.Defences.originalNoticeWindows c.chain cut {}).mapError AssignedSetoff.Issue.notice
  let asked ← (counter.range n.active.extent).mapError AssignedSetoff.Issue.history
  let results := NoticeBoundarySearch.compareReadings book fund unchanged asked grant.part n counter
    (day 8) cut docs.1 docs.2 kept lost
  let applied := fun (row : Except AssignedSetoff.Issue (Setoff.Result String)) =>
    row.toOption.map (fun ledger => ledger.applied n.id)
  return (results.map fun pair => (applied pair.1,applied pair.2)).eraseDups

/-- Возможность 50 000 по первому чтению и нуля по второму в отдельных
версиях не даёт такого сочетания на одних фактах. -/
example : comparedAmounts [] [] = .ok
    [(some 50000,some 50000),(some 20000,some 50000),(some 0,some 50000),(some 0,some 0)] ∧
    comparedAmounts [day 8] [day 9 1] = .ok [(some 0,some 50000)] := by
  exact ⟨rfl,rfl⟩

private def reviewedOpening (reading : AssignedSetoff.Reading) :=
  let n := statement 12
  AssignedSetoff.assess price (otherBook 12) (suppliedBasis n) n reading

private def bookLeft : AssignedSetoff.Reading → Nat
  | .sarbash2016 | .inclusive322 => 60000
  | .plenum54 => 10000

private theorem openingAmounts (reading : AssignedSetoff.Reading) :
    (reviewedOpening reading).toOption.join.map (fun r => (r.holder,r.retained,r.holderRemaining,r.applied)) =
      some (fund,40000,bookLeft reading,60000-bookLeft reading) := by
  cases reading <;> rfl

/-- Одна и та же уступка 60 000 из 100 000. Проверяются зарегистрированные
выводы о принадлежности и погашении для обеих трактовок. -/
example (reading : AssignedSetoff.Reading) :
    let n := statement 12
    ∃ r prior, AssignedSetoff.assess price (otherBook 12) (suppliedBasis n) n reading = .ok (some r) ∧
      Consistency.Composition.Witness ClaimTransferConsistency.model
        (AssignedOpeningBalance.opening price 60000 (day 14)) prior ∧
      prior.holder = fund ∧ prior.retainedLeft = 40000 ∧ prior.holderLeft = 60000 ∧
      r.holderRemaining = (match reading with | .sarbash2016 | .inclusive322 => 60000 | .plenum54 => 10000) := by
  intro n
  have present := openingAmounts reading
  have success : ∃ r, reviewedOpening reading = .ok (some r) := by
    cases h : reviewedOpening reading with
    | error => simp [h,Except.toOption] at present
    | ok opt => cases opt with
      | none => simp [h,Except.toOption] at present
      | some r => exact ⟨r,rfl⟩
  obtain ⟨r,run⟩ := success
  obtain ⟨p,w,_,holder,retained,share⟩ := AssignedOpeningBalance.joint price (otherBook 12)
    (suppliedBasis n) n reading [] .unresolved r (day 14) 60000 rfl run
    ⟨⟨rfl,by decide,by decide,by decide,by decide,by decide⟩,rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl
  rw [run] at present
  change some (r.holder,r.retained,r.holderRemaining,r.applied) =
    some (fund,40000,bookLeft reading,60000-bookLeft reading) at present
  simp only [Option.some.injEq,Prod.mk.injEq] at present
  obtain ⟨who,old,remaining,posted⟩ := present
  have cap : bookLeft reading ≤ 60000 := by cases reading <;> decide
  obtain ⟨_,_,_,_,notice,_⟩ := AssignedSetoff.assessed_account price (otherBook 12) (suppliedBasis n)
    n reading [] .unresolved r run
  change r.ledger.applied r.notice.id = _ at posted
  rw [notice] at posted
  exact ⟨r,p,run,w,holder.trans who,retained.trans old,by omega,remaining⟩

/-- Остаток цедента, остаток цессионария, встречный долг, сумма зачёта. -/
private def balances (c : Case String) (due : Nat) (s : Setoff.Notice String)
    (earlyScope := AssignedSetoff.EarlyScope.unresolved) (reading := AssignedSetoff.Reading.plenum54) := do
  let some r ← AssignedSetoff.assess c (otherBook due) (suppliedBasis s) s reading (earlyScope := earlyScope) | throw Issue.scope
  let counter ← (r.ledger.remaining s.active.target r.ledger.asOf).mapError Issue.history
  return (r.retained, r.holderRemaining, counter, r.applied)

/-- Расчёт той же книги и того же заявления общим механизмом. Обеим
проверкам передаётся действительный приобретатель. Здесь явно ограничиваем
зачёт уступленной долей. Основание встречного долга возникло до уведомления. -/
private def postOnShare (c : Case String) (due : Nat) (s : Setoff.Notice String) := do
  let some cut := s.delivered | throw Issue.scope
  let (some g, duty) ← (c.snapshot cut).mapError Issue.transfer | throw Issue.scope
  let holder := (← (c.chain.atTime cut).mapError Issue.transfer).account.holder
  let other := otherBook due
  let b := {other with duties := duty :: other.duties}
  let limited := {s with passive := {s.passive with extent := .part g.part}}
  let r ← (Setoff.postAssigned b limited holder cut).mapError Issue.history
  return r.applied s.id

private def partPaid := paid price (day 11) (.pay ⟨customer,fund,rub,20000,false⟩)

private def paidReview :=
  let n := statement 8
  AssignedSetoff.assess partPaid (otherBook 8) (suppliedBasis n) n

/-- Платёж поступил фонду до заявления о зачёте. Изменение назначения
этого платежа в сверяемой ведомости меняет вывод о совместимости. -/
example : ∃ r, paidReview = .ok (some r) ∧ r.holderRemaining = 0 ∧ r.applied = 40000 ∧
    let report : ClaimTransferConsistency.Result String := ⟨fund,40000,40000,0,20000⟩
    Consistency.Composition.Witness ClaimTransferConsistency.model
      (AssignedPaymentBalance.statement partPaid 60000 (day 14) 20000 0) report ∧
    ¬ Consistency.Composition.Witness ClaimTransferConsistency.model
      (AssignedPaymentBalance.statement partPaid 60000 (day 14) 0 20000) report := by
  let n := statement 8
  have observed : paidReview.toOption.join.map (fun r => (r.holder,r.holderBefore,r.retained,
      r.holderRemaining,r.applied)) = some (fund,40000,40000,0,40000) := rfl
  cases run : paidReview with
  | error => simp [run,Except.toOption] at observed
  | ok opt => cases opt with
    | none => simp [run,Except.toOption] at observed
    | some r =>
      rw [run] at observed
      change some (r.holder,r.holderBefore,r.retained,r.holderRemaining,r.applied) = _ at observed
      simp only [Option.some.injEq,Prod.mk.injEq] at observed
      obtain ⟨who,before,old,left,used⟩ := observed
      refine ⟨r,rfl,left,used,?_⟩
      intro report
      have check (buyerCash oldCash : Nat) := AssignedPaymentBalance.reconcile partPaid (otherBook 8)
        (suppliedBasis n) n .sarbash2016 [] .unresolved r (day 14) 60000 buyerCash oldCash rfl run
        ⟨⟨rfl,(by decide : fund ≠ seller),(by decide : fund ≠ customer),(by decide : seller ≠ customer),
          (by decide : 0 < 100000),(by decide : 0 < 60000)⟩,rfl⟩ rfl
      obtain ⟨s,read,good⟩ := check 20000 0
      obtain ⟨s',read',bad⟩ := check 0 20000
      cases Except.ok.inj (read.symm.trans read')
      have amounts := congrArg (Except.map (fun state => (ClaimTransfer.ChainState.account state |>.otherUnapplied,
        ClaimTransfer.ChainState.account state |>.discharged))) read
      change Except.ok (0,20000) = Except.ok (s.account.otherUnapplied,s.account.discharged) at amounts
      have excess := congrArg Prod.fst (Except.ok.inj amounts)
      have discharged := congrArg Prod.snd (Except.ok.inj amounts)
      obtain ⟨_,_,_,_,notice,_⟩ := AssignedSetoff.assessed_account partPaid (otherBook 8) (suppliedBasis n)
        n .sarbash2016 [] .unresolved r run
      change r.ledger.applied r.notice.id = 40000 at used
      rw [notice] at used
      have same : ClaimTransferConsistency.Result.mk r.holder (r.holderRemaining + r.ledger.applied n.id)
          r.retained s.account.otherUnapplied s.account.discharged = report := by
        simp [report,who,left,used,old,← show 0 = s.account.otherUnapplied from excess,
          ← show 20000 = s.account.discharged from discharged]
      dsimp only at good bad
      rw [same] at good bad
      obtain ⟨accepted,posting⟩ := good.mpr ⟨who,before,old,excess.symm⟩
      refine ⟨accepted,fun wrong => ?_⟩
      have mismatch : r.holderBefore = 60000 := (bad.mp ⟨wrong,posting⟩).2.1
      omega

private def paysFund (amount : Nat) (order := 0) :=
  paid price (day 14 order) (.pay ⟨customer, fund, rub, amount, false⟩)

/-- Частичная уступка 60 000 из 100 000. При платеже ровно 60 000 в момент
доставки заявления оба расчёта требуют уточнить порядок. Соседние отметки показывают цену этого выбора. -/
theorem sameTimePaymentAndSetoff :
    let s := statement 8
    balances (paysFund 60000) 8 s = .error (.history .chronology) ∧
    postOnShare (paysFund 60000) 8 s = .error (.history .chronology) ∧
    balances (paysFund 59999) 8 s = .error (.history .chronology) ∧
    balances (paysFund 60000) 8 {s with orderInDay := 1} = .ok (40000, 0, 50000, 0) ∧
    balances (paysFund 60000 1) 8 s = .ok (40000, 10000, 0, 50000) := by
  repeat' first | apply And.intro | rfl

/-- Полная уступка. Законное основание досрочного зачёта задано с 8-го дня,
уведомление об уступке получено на 10-й, заявление о зачёте — на 14-й,
обычный срок — на 20-й. Контроли убирают основание или переносят заявление
на обычный срок. -/
theorem earlySetoffAfterAssignment :
    let c := price .whole
    let normal := statement 20
    let early := {normal with activeEarlyByLaw := some ("установленное законом основание", day 8)}
    let mature := {early with delivery := .received 20}
    balances c 20 early = .error .earlySetoffScope ∧
    balances c 20 early .includesAssignee = .ok (0, 50000, 0, 50000) ∧
    balances c 20 early .originalOnly = .ok (0, 100000, 50000, 0) ∧
    balances c 20 early .includesAssignee .sarbash2016 = .ok (0, 50000, 0, 50000) ∧
    balances c 20 {early with activeEarlyByLaw := some ("основание", day 11)} .includesAssignee .sarbash2016 =
      .ok (0, 100000, 50000, 0) ∧
    balances c 20 {early with limit := some 0} = .ok (0, 100000, 50000, 0) ∧
    postOnShare c 20 early = .ok 50000 ∧
    balances c 20 normal = .ok (0, 100000, 50000, 0) ∧ postOnShare c 20 normal = .ok 0 ∧
    balances c 20 mature .includesAssignee = .ok (0, 50000, 0, 50000) ∧
    balances c 20 mature .originalOnly = .ok (0, 50000, 0, 50000) ∧
    postOnShare c 20 mature = .ok 50000 := by
  repeat' first | apply And.intro | rfl

private def resale (who : String) : ClaimTransfer.Proposal String String := {
  id := "вторая уступка", move := ⟨"цена", customer, fund, who, day 12⟩
  route := .agreement true true
}

private def addDeal (c : Case String) (p : ClaimTransfer.Proposal String String) : Case String :=
  {c with chain := {c.chain with subsequent := [⟨p, none⟩]}}

/-- Разные результаты сверки по исходному делу. После повторной уступки
ведомость первого приобретателя не описывает долю нового кредитора. -/
example :
    let n := statement 8
    let check := fun c (s : Setoff.Notice String) =>
      AssignedPaymentReview.review c (otherBook 8) (suppliedBasis s) s
    check partPaid n = .ok (.interval 20000 0 0 0 0) ∧
    check (addDeal price (resale "банк")) n = .ok .incompatible ∧
    check (paysFund 60000) n = .error (.history .chronology) ∧
    check partPaid {n with delivery := .undelivered} = .ok .undelivered := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Расхождение в сумме самого зачёта не меняет назначения предыдущего
платежа. При спорной доставке письма вывод зависит от того, существенно
ли время уведомления для выбранной трактовки. -/
example :
    let n := statement 12
    let check := fun c rd => AssignedPaymentReview.review c (otherBook 12) (suppliedBasis n) n rd
    let disputed := {price with chain := {price.chain with base := {price.chain.base with
      notices := [{letter with delivery := .unproved}]}}}
    balances partPaid 12 n (reading := .sarbash2016) = .ok (40000,40000,50000,0) ∧
    balances partPaid 12 n (reading := .plenum54) = .ok (40000,0,10000,40000) ∧
    check partPaid .sarbash2016 = .ok (.interval 20000 0 0 0 0) ∧
    check partPaid .plenum54 = .ok (.interval 20000 0 0 0 0) ∧
    check disputed .sarbash2016 = .error (.notice .delivery) ∧
    check disputed .plenum54 = .ok (.interval 0 0 0 0 0) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example :
    let n := statement 12
    let disputed := {partPaid with chain := {partPaid.chain with base := {partPaid.chain.base with
      notices := [{letter with delivery := .unproved}]}}}
    let objection := fun t => ClaimTransfer.Defences.assess disputed.chain
      ⟨"возражение",deal.move.right,customer,.original,seller,day t,none,true⟩ fund (day 14)
    objection 3 = .ok .preserved ∧ objection 12 = .error .delivery ∧
    AssignedPaymentReview.review disputed (otherBook 12) (suppliedBasis n) n = .error (.notice .delivery) ∧
      AssignedPaymentReview.priorReview disputed n = .ok (.interval 20000 0 0 0 0) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- При одном спорном письме варианты доставки для разных оснований
связаны. Промежуточной даты доставки в выписке нет. -/
example :
    let disputed := {partPaid with chain := {partPaid.chain with base := {partPaid.chain.base with
      notices := [{letter with delivery := .unproved}]}}}
    let check := DefenceNoticeCompletion.assess disputed.chain (day 14) {}
    let evidence := DefenceNoticeCompletion.explainCase disputed.chain (day 14) {}
    check [day 12,day 13] [] = .ok true ∧ check [] [day 12,day 13] = .ok true ∧
      check [day 12] [day 13] = .ok false ∧ check [day 3] [day 13] = .ok true ∧
      evidence [day 3] [] = .ok (some ⟨[day 7],[]⟩) ∧
      evidence [day 3] [day 13] = .ok (some ⟨[day 7],[day 7]⟩) ∧
      evidence [day 12] [day 13] = .ok none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- При неопределённой дате письмо допускает доставку ровно в момент
возникновения первого основания и до возникновения второго. -/
example :
    let disputed := {partPaid with chain := {partPaid.chain with base := {partPaid.chain.base with
      notices := [{letter with delivery := .unproved}]}}}
    let check := DefenceNoticeWindows.assess disputed.chain (day 14) {}
    check [day 12] [day 13] = .ok (some [day 12]) ∧
      check [⟨12,1⟩] [⟨12,2⟩] = .ok (some [⟨12,1⟩]) ∧
      check [day 13] [day 12] = .ok none ∧
      DefenceNoticeWindows.assess partPaid.chain (day 14) {} [day 12] [day 13] = .ok none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Один и тот же вопрос об основании от 12-го числа при разных
установленных исходах остальных возражений. -/
example :
    let disputed := {partPaid with chain := {partPaid.chain with base := {partPaid.chain.base with
      notices := [{letter with delivery := .unproved}]}}}
    let outcomes := DefenceNoticeWindows.possibleOutcomes disputed.chain (day 14) {}
    outcomes [] [] (day 12) = .ok [true, false] ∧
      outcomes [day 13] [] (day 12) = .ok [true] ∧
      outcomes [] [day 11] (day 12) = .ok [false] ∧
      outcomes [day 13] [day 11] (day 12) = .ok [] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def repurchased (notify : Bool) : Case String :=
  let back := resale seller
  let c := addDeal price back
  let again := {letter with
    deal := back.id, sender := fund, namedCreditor := seller
    sent := day 12, delivery := .received (day 13)}
  let base := c.chain.base
  {c with chain := {c.chain with base := {base with notices := if notify then [letter, again] else [letter]}}}

private def ownership (c : Case String) (stamp : Moment) := (c.chain.atTime stamp).map fun s =>
  (s.account.holder, s.account.retained, s.account.holderBalance)

/-- Подрядчик вернул всю уступленную фонду часть. Заказчик платит ему ровно
весь остаток. Сопоставляем два описания платежа и отдельно меняем лишь
доставку письма об обратной уступке. -/
theorem fullPaymentAfterRepurchase :
    let c := repurchased false
    let cash : ClaimTransfer.Payment String Setoff.Subject := ⟨customer, seller, rub, 100000, false⟩
    ownership c (day 14) = .ok (seller, 40000, 60000) ∧
    ownership (paid c (day 15) (.pay cash)) (day 15) = .ok (seller, 0, 0) ∧
    ownership (paid c (day 15) (.pay {cash with quantity := 50000})) (day 15) = .error .paymentAllocation ∧
    ownership (paid c (day 15) (.payAllocated cash 40000)) (day 15) = .ok (seller, 0, 0) ∧
    ownership (paid (repurchased true) (day 15) (.pay cash)) (day 15) = .ok (seller, 0, 0) := by
  repeat' first | apply And.intro | rfl

private def viaAgent (addFailedDeal : Bool) : Case String :=
  let attempt := {resale "банк" with route := .agreement false true}
  let c := if addFailedDeal then addDeal price attempt else price
  paid c (day 15) (.pay ⟨customer, agent, rub, 20000, true⟩)

private def transfers (c : Case String) := (c.chain.transfersAt (day 15)).map fun xs =>
  xs.map (fun x => (x.proposal.id, x.proposal.move.toParty, x.quantity))

private def collections (c : Case String) := (c.chain.atTime (day 15)).map fun s =>
  (s.account.retained, s.account.holderBalance, s.account.discharged, s.collected agent fund)

/-- Добавили только несостоявшуюся сделку фонда с банком. Получатель,
полномочие и сумма платежа остались теми же. Последний столбец — сколько
выписка относит к деньгам у представителя для фонда. -/
theorem failedDealPreservesCollections :
    transfers (viaAgent false) = .ok [(deal.id, fund, 60000)] ∧
    transfers (viaAgent true) = transfers (viaAgent false) ∧
    collections (viaAgent false) = .ok (40000, 40000, 20000, 20000) ∧
    collections (viaAgent true) = .ok (40000, 40000, 20000, 20000) := by
  repeat' first | apply And.intro | rfl

private def forwarded (c : Case String) (toParty : String) (amount : Nat) := Id.run do
  let base := c.chain.base
  let row := ClaimTransfer.Entry.mk base.claim.id "перечисление" (day 16)
    (.forward "платёж" ⟨agent, toParty, rub, amount, false⟩)
  return {c with chain := {c.chain with base := {base with payments := base.payments ++ [row]}}}

private def heldAfter (c : Case String) :=
  (c.chain.atTime (day 16)).map fun s =>
    (s.collected agent fund, s.collected seller fund, s.account.receivedBy fund, s.account.discharged)

/-- Представитель частично передал деньги. Учтены фактический получатель
и предел остатка. Цедент ничего не получал, второго погашения нет. -/
theorem agentRemittancePreservesPrincipal :
    heldAfter (forwarded (viaAgent false) fund 12000) = .ok (8000, 0, 12000, 20000) ∧
    heldAfter (forwarded (viaAgent true) fund 12000) = .ok (8000, 0, 12000, 20000) ∧
    heldAfter (forwarded (viaAgent false) seller 12000) = .error .wrongReceipt ∧
    heldAfter (forwarded (viaAgent true) fund 20001) = .error .unsupportedRemittance := by
  repeat' first | apply And.intro | rfl

end Obligations.Audit.AssignmentSetoff
