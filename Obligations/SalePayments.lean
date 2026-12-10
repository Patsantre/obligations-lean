import Obligations.PaymentAllocation

/-! Две продажи одинакового товара теми же сторонами за одинаковую цену.
Договоры различаются по номеру. Цены даны в рублях, платежи и остатки в копейках. Все примеры проверены через вход postById. -/

namespace Obligations.PaymentAllocation
namespace SalePayments

private def contracts (firstDue secondDue : Nat) (firstSecurity secondSecurity : Security) :
    Sales String String Nat where
  seller := "продавец"
  buyer := "покупатель"
  first := ⟨"А", 17, 120, firstDue, firstSecurity⟩
  second := ⟨"Б", 17, 120, secondDue, secondSecurity⟩
  distinct := by change "А" ≠ "Б"; decide

private def staggered := contracts 8 15 .securedOtherwise .penaltyOnly
private def simultaneous := contracts 8 8 .unsecured .unsecured

private def balances {s : Sales String String Nat} (result : Except Unresolved (Position s)) :
    Except Unresolved Amounts :=
  result.map Position.balances

/-- По исходному содержанию обязанности цены совпадают. Принадлежность
платежа конкретной продаже определяется по договору. -/
example : (staggered.sale .first).payment = (staggered.sale .second).payment ∧
    staggered.lookup "А" = some .first ∧ staggered.lookup "Б" = some .second :=
  ⟨rfl, lookupContractIds staggered⟩

/-- Четыре самостоятельных варианта для одного исходного состояния.
На 10-й день наступил только срок А. На 16-й наступили оба, и по Б есть
только неустойка. По смыслу п. 40 Пленума ВС № 54 это необеспеченный долг. -/
example :
    let start := staggered.opening
    balances (start.postById 10 .absent 10000) = .ok ⟨2000, 12000⟩ ∧
    balances (start.postById 16 .absent 10000) = .ok ⟨12000, 2000⟩ ∧
    balances (start.postById 16 (.promptlyAfter "А") 10000) = .ok ⟨2000, 12000⟩ ∧
    balances (start.postById 16 .late 10000) = .ok ⟨12000, 2000⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Оба долга необеспечены, первым гасится долг с более ранним сроком.
Приоритет вместил 120 рублей из 150. Остальные 30 идут во второй долг. -/
example : balances ((contracts 8 15 .unsecured .unsecured).opening.postById 16 .absent 15000)
    = .ok ⟨0, 9000⟩ := rfl

/-- После первого платежа в счёт Б остатки равны 120 и 60. При совпадении
сроков и обеспечения следующие 90 распределяются как 60 и 30. Проверяем
получившиеся требования продавца к покупателю и состояние после доплаты. -/
example :
    let result := do
      let p ← simultaneous.opening.postById 8 (.atPayment "Б") 6000
      p.postById 9 .absent 9000
    let claims := result.map (fun p => (p.claim .first, p.claim .second))
    balances result = .ok ⟨6000, 3000⟩ ∧
    claims = .ok (some ⟨"покупатель", "продавец", .perform (.pay 60)⟩,
                  some ⟨"покупатель", "продавец", .perform (.pay 30)⟩) ∧
    (result.bind (fun p => p.postById 10 .absent 9000)).map
      (fun p => (p.claim .first, p.claim .second)) = .ok (none, none) :=
  ⟨rfl, rfl, rfl⟩

/-- Рубль между равными долгами делится по 50 копеек. Для одной
копейки потребуется дополнительно определить порядок округления. Неизвестный номер и избыток над
назначенным долгом также требуют дополнительных сведений. -/
example :
    let start := simultaneous.opening
    balances (start.postById 8 .absent 100) = .ok ⟨11950, 11950⟩ ∧
    balances (start.postById 8 .absent 1) = .error .fractionalUnit ∧
    balances (start.postById 8 (.atPayment "В") 10000) = .error .unknownContract ∧
    balances (start.postById 8 (.atPayment "А") 15000) = .error .exceedsDesignatedDebt ∧
    balances (start.postById 8 .absent 25000) = .error .exceedsTotal :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- В обоих бессрочных обязательствах нет различия по наступлению срока.
При одинаковом обеспечении преимущество определяется датой возникновения.
Пока дней возникновения два разных, более ранний долг включается первым. -/
example :
    let balances : Amounts := ⟨12000, 8000⟩
    let post := fun (t : PairTiming) (sec : Security) =>
      (t.credit sec .unsecured (fun _ => false) 20 .absent balances 10000).map (fun x => x.shares)
    post (.withoutDeadlines 8 3) .unsecured = .ok ⟨2000, 8000⟩ ∧
    post (.withoutDeadlines 3 8) .unsecured = .ok ⟨10000, 0⟩ ∧
    post (.withoutDeadlines 3 8) .securedOtherwise = .ok ⟨2000, 8000⟩ ∧
    post (.withoutDeadlines 3 3) .unsecured = .ok ⟨6000, 4000⟩ ∧
    post (.withoutDeadlines 3 21) .unsecured = .error .claimNotYetArisen := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- По А давность истекла, по Б сохраняется требование в 80 рублей.
Должник платит 100 рублей. Без назначения 20 рублей остаются для отдельной
квалификации. Если должник в момент платежа указал А, учитывается его воля. -/
example :
    let balances : Amounts := ⟨12000, 8000⟩
    let times := PairTiming.dated 3 8
    let post := fun expired direction =>
      (times.credit .unsecured .securedOtherwise expired 20 direction balances 10000).map
        (fun x => (x.shares, x.unapplied))
    let expiredA := fun side => decide (side = Side.first)
    post expiredA .absent = .ok (⟨0, 8000⟩, 2000) ∧
    post expiredA .late = .ok (⟨0, 8000⟩, 2000) ∧
    post expiredA (.promptlyAfter .first) = .ok (⟨10000, 0⟩, 0) ∧
    post (fun _ => true) .absent = .error .bothTimeBarredWithoutDesignation := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end SalePayments
end Obligations.PaymentAllocation
