import Obligations.SolidaryRecourse

/-! Глава 2, §§ 18–22. Рубли; все суммы в примерах делятся точно, кроме
специальной проверки остатка. -/
namespace Obligations.PluralExamples
open PluralObligation PluralObligation.Account PluralObligation.Recourse

/-- Участники одной стороны — пронумерованные лица; другая сторона отдельна. -/
private def parties (n : Nat) (h : 2 ≤ n) : Parties (Option (Fin n)) n :=
  ⟨h, some, fun _ _ eq => Option.some.inj eq, none, by simp⟩

private def family := parties 2 (by decide)
private def father : Fin 2 := 0
private def son : Fin 2 := 1
private def price := Division.equal 2 60000
private def tractorPrice := start (Exposure.severalCreditors price)

-- Из § 18 взяты стороны и предмет. Цена 120 000 ₽ задана для расчёта.
-- Сын получил все деньги. Его собственная доля погашена, остаток платежа
-- предназначен отцу. Исход зависит от полномочия сына принять его за отца.
example :
    let forSon := tractorPrice.handTo family son (some son) .unauthorized 120000
    let forFather := forSon.handTo family father (some son) .unauthorized
      (120000 - tractorPrice.creditable son 120000)
    forFather.claim family id son = none ∧
      forFather.claim family id father = some ⟨none, some father, .perform 60000⟩ ∧
      (forSon.handTo family father (some son) .authorized
        (120000 - tractorPrice.creditable son 120000)).remaining = 0 := by
  repeat' first | rfl | apply And.intro | decide

-- Та же структура долей обращена в другую сторону в примере с арендаторами.
example :
    let tenants := start (Exposure.severalDebtors (Division.equal 2 30000))
    let settled := tenants.post 0 60000
    settled.claim family id 0 = none ∧
      settled.claim family id 1 = some ⟨some 1, none, .perform 30000⟩ := by
  repeat' first | rfl | apply And.intro | decide

example :
    ({} : Grounds).regime = .several ∧
      ({ indivisiblePerformance := true } : Grounds).regime = .solidary ∧
      ({ connectedWithBusiness := true } : Grounds).regime = .solidary ∧
      ({ connectedWithBusiness := true, businessPresumptionDisplaced := true } : Grounds).regime =
        .several ∧
      (Division.equal? 3 100).isNone ∧ (Division.equal? 3 99).isSome := by
  repeat' first | rfl | apply And.intro | decide

-- Договором определены разные внешние доли обязательства. Платёж второго
-- в пределах его доли не уменьшает первую.
example :
    let unequal : Division 2 100 := ⟨fun i => if i = 0 then 75 else 25, by decide⟩
    let terms := debtorExposure {} 2 100 (some unequal)
    terms.map (fun t => ((start t).post 1 60).claimAmount 0) = some 75 ∧
      terms.map (fun t => ((start t).post 1 60).remaining) = some 75 := by
  repeat' first | rfl | apply And.intro | decide

private def loan : External 3 1200000 := start .solidaryDebtors
private def borrowers := parties 3 (by decide)
private def burden := Division.equal 3 400000
private def paidInFull := loan.post 0 1200000
private def liquidation : Recovery burden 0 := .loss 1 (by decide) 400000 (by decide)

-- Первый иск и состоявшееся решение оставляют 1,2 млн доступными по
-- солидарному требованию. После получения 200 тыс. остаётся ровно 1 млн.
example :
    let demanded := loan.afterEvent (.demand 0 1200000)
    let awarded := demanded.afterEvent (.judgment 0 1200000)
    let paid := awarded.afterEvent (.satisfied 0 200000)
    awarded.claimAmount 1 = 1200000 ∧ paid.claimAmount 0 = 1000000 ∧
      paid.claimAmount 1 = 1000000 ∧ paid.claimAmount 2 = 1000000 := by decide

-- Пример Сарбаша: 1 млн основного долга плюс 200 тыс. процентов. Полное
-- исполнение одним заёмщиком прекращает внешнее требование ко всем троим.
example :
    loan.claimAmount 2 = 1200000 ∧ paidInFull.claim borrowers id 2 = none ∧
      initialExcess paidInFull burden 0 = 800000 ∧
      afterFullPayment paidInFull burden borrowers id 0 0 .ordinary 0 = .ok none ∧
      afterFullPayment paidInFull burden borrowers id 0 1 .ordinary 0 =
        .ok (some ⟨some 1, some 0, .perform 400000⟩) ∧
      afterFullPayment paidInFull burden borrowers id 0 2 .ordinary 0 =
        .ok (some ⟨some 2, some 0, .perform 400000⟩) := by
  repeat' first | rfl | apply And.intro | decide

-- Ликвидация: 400 тыс. невзысканного делятся на двоих, включая плательщика.
-- Если третий уже возместил свои первоначальные 400 тыс., остаётся 200 тыс.
example :
    afterFullPayment paidInFull burden borrowers id 0 2 liquidation 0 =
      .ok (some ⟨some 2, some 0, .perform 600000⟩) ∧
      afterFullPayment paidInFull burden borrowers id 0 2 liquidation 400000 =
        .ok (some ⟨some 2, some 0, .perform 200000⟩) ∧
      afterFullPayment paidInFull burden borrowers id 0 1 liquidation 0 = .ok none := by
  repeat' first | rfl | apply And.intro | decide

-- Учебный вариант с двумя заёмщиками. Собственная доля 600 тыс.
-- Принято 700 тыс.; внешний остаток и регресс имеют разных кредиторов.
example :
    let account : External 2 1200000 := start .solidaryDebtors
    let after := account.post 0 700000
    let intern := Division.equal 2 600000
    after.claim family id 1 = some ⟨some 1, none, .perform 500000⟩ ∧
      betweenTwo after intern family id 0 1 0 = some ⟨some 1, some 0, .perform 100000⟩ ∧
      betweenTwo after intern family id 0 1 100000 = none ∧
      (after.post 1 900000).remaining = 0 ∧ after.creditable 1 900000 = 500000 ∧
      betweenTwo (account.post 0 600000) intern family id 0 1 0 = none := by
  repeat' first | rfl | apply And.intro | decide

-- Давность истекла и заявлена только первым. Второй отвечает в пределах
-- того же фактического остатка. Общее возражение доступно обоим.
example :
    let facts : Fin 3 → SeveralDebtors.ClaimFacts := fun _ => ⟨True, False, False⟩
    let expired := SeveralDebtors.record facts 0 .periodExpires
    let pleaded := SeveralDebtors.record expired 0 .limitationPleaded
    let a := loan.post 2 200000
    ¬ a.passesClaimChecks pleaded False 0 1000000 ∧
      a.passesClaimChecks pleaded False 1 1000000 ∧
      ¬ a.passesClaimChecks pleaded False 1 1000001 ∧
      ¬ a.passesClaimChecks pleaded True 1 1000000 := by
  simp [passesClaimChecks, claimAmount, remaining, received, post, creditable, start,
    SeveralDebtors.record, SeveralDebtors.PersonalEvent.apply, SeveralDebtors.ClaimFacts.PassesTwoChecks,
    loan] <;> decide

-- Сработавший зачёт по § 22. Встречное требование 1,4 млн погашено в
-- совпадающей части. Избыток 200 тыс. остаётся у заявителя, регресс 800 тыс.
example :
    let (closed, left) := effectiveSetoff loan 0 1400000
    closed.remaining = 0 ∧ left = 200000 ∧ initialExcess closed burden 0 = 800000 := by
  repeat' first | rfl | apply And.intro | decide

end Obligations.PluralExamples
