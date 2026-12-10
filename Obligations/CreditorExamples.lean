import Obligations.SolidaryCreditors
import Obligations.Sale

namespace Obligations.CreditorExamples
open PluralObligation SolidaryCreditors

private def creditors (n : Nat) (h : 2 ≤ n) : Parties (Option (Fin n)) n :=
  ⟨h, some, fun _ _ eq => Option.some.inj eq, none, by simp⟩

private def lenders := creditors 3 (by decide)
private def loan : External 3 1000000 := Account.start .solidaryCreditors
private def terms : Terms 3 := ⟨10, fun i => if i = 0 then 20 else 0⟩
private def notices : List (Demand 3) :=
  [⟨0, .received 11, true⟩, ⟨1, .deemedDelivered 12, true⟩, ⟨2, .undelivered, true⟩]

-- Один заимодавец дал отсрочку до дня 20. Второй вправе требовать
-- возврата на общих условиях. При общей отсрочке ответ изменяется и для него.
example :
    moneyClaim loan lenders id terms 0 11 = none ∧
    moneyClaim loan lenders id terms 1 11 = some ⟨none, some 1, .perform 1000000⟩ ∧
    moneyClaim loan lenders id {terms with dueDay := 20} 1 11 = none ∧
    direction terms notices 11 = .free ∧ direction terms notices 12 = .one 1 ∧
    direction terms (⟨2, .received 13, true⟩ :: notices) 13 = .competing :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private def pay (day : Nat) (beneficiary actual : Fin 3) (authority : ProperRecipient.Authority)
    (amount : Nat) :=
  receive loan lenders terms notices day beneficiary (some actual) authority amount

example :
    (pay 11 2 2 .unauthorized 1000000).map (fun p => p.account.remaining) = .ok 0 ∧
    (pay 12 2 2 .unauthorized 1000000).map (fun p => p.account.remaining) = .error .anotherClaimant ∧
    (pay 12 1 2 .unauthorized 1000000).map (fun p => p.account.remaining) = .error .unauthorized ∧
    (pay 12 1 2 .authorized 1100000).map (fun p =>
      (p.account.remaining, p.receipt.receiver, p.receipt.credited, p.excess)) =
        .ok (0, 1, 1000000, 100000) := ⟨rfl, rfl, rfl, rfl⟩

-- Синдикат Сарбаша. По соглашению доли каждого поступления составляют
-- 30 %, 50 % и 20 %. Капитальная сумма 1 млн ₽ задана для вычисления.
private def syndicate (credit : Nat) : Option (Division 3 credit) :=
  let amounts := fun i : Fin 3 => credit * (if i = 0 then 30 else if i = 1 then 50 else 20) / 100
  if h : sumMembers 3 amounts = credit then some ⟨amounts, h⟩ else none

private def accounts (cash forwarded : Nat) := do
  let p ← (pay 12 1 1 .unauthorized cash).toOption
  let shares ← syndicate p.receipt.credited
  let book := (distribute p.receipt shares).forward 0 forwarded
  return (p.account.remaining, book.claim lenders id 0, book.claim lenders id 1, book.claim lenders id 2)

example :
    accounts 1000000 120000 = some
      (0, some ⟨some 1, some 0, .perform 180000⟩, none, some ⟨some 1, some 2, .perform 200000⟩) ∧
    accounts 400000 0 = some
      (600000, some ⟨some 1, some 0, .perform 120000⟩, none, some ⟨some 1, some 2, .perform 80000⟩) :=
  ⟨rfl, rfl⟩

-- Два фактических платежа разным кредиторам. Сначала третий получает
-- 400 тыс., затем второй предъявляет требование и получает остаток.
-- У первого возникают два отдельных требования к разным получателям.
private def splitPayment := do
  let early ← (pay 11 2 2 .unauthorized 400000).toOption
  let late ← (receive early.account lenders terms notices 12 1 (some 1) .unauthorized 800000).toOption
  let firstShares ← syndicate early.receipt.credited
  let lastShares ← syndicate late.receipt.credited
  return (early.account.remaining, late.account.remaining, late.excess,
    (distribute early.receipt firstShares).claim lenders id 0,
    (distribute late.receipt lastShares).claim lenders id 0)

example : splitPayment = some (600000, 0, 200000,
    some ⟨some 2, some 0, .perform 120000⟩, some ⟨some 1, some 0, .perform 180000⟩) := rfl

-- Двое супругов приобретают одну вещь. По условиям примера передача уже
-- надлежащая по количеству, месту и качеству. Оба требования используют один факт передачи.
private def spouses := creditors 2 (by decide)
private def lamp := (Content.perform (SaleAct.transferOwnership "лампа"))
private def buying : Terms 2 := ⟨3, fun _ => 0⟩

example : ∃ h, deliverItem .pending spouses buying [] 5 1 (some 1) .unauthorized = .ok h ∧
    (itemDuty spouses lamp buying 0 h).DueAndOutstanding 4 ∧
    ¬ (itemDuty spouses lamp buying 0 h).DueAndOutstanding 5 ∧
    ¬ (itemDuty spouses lamp buying 1 h).DueAndOutstanding 5 := by
  refine ⟨.fulfilled ⟨5, true⟩, rfl, ?_, ?_, ?_⟩
  all_goals simp [itemDuty, buying, DatedDuty.DueAndOutstanding] <;> decide

end Obligations.CreditorExamples
