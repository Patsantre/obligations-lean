import Obligations.Basic

/-! Сарбаш, с. 13 и 26–27. Две основные обязанности по одной купле-продаже.
Исходные примеры используют цену в целых рублях. Другой тип цены позволяет
описать валютную оговорку при той же обязанности передать вещь.
Рассматриваем требования в момент, когда обе обязанности уже возникли и сохраняются. -/

namespace Obligations

structure Sale (Party Item : Type) (Price : Type := Nat) where
  seller : Party
  buyer : Party
  item : Item
  price : Price

abbrev Sale.priceRubles (s : Sale Party Item) : Nat := s.price

inductive SaleAct (Item : Type) where
  | transferOwnership (item : Item)
  | pay (rubles : Nat)
  | payWithKopecks (rubles : Nat) (kopecks : {n : Nat // 0 < n ∧ n < 100})
  deriving DecidableEq

/-- Целые рубли сохраняют то же содержание требования, что в исходном договоре.
Остаток после платежа может включать от одной до 99 копеек. -/
def SaleAct.fromKopecks {Item : Type} (amount : Nat) : SaleAct Item :=
  if whole : amount % 100 = 0 then .pay (amount / 100)
  else .payWithKopecks (amount / 100) ⟨amount % 100, Nat.zero_lt_of_ne_zero whole,
    Nat.mod_lt _ (by decide)⟩

@[simp] theorem SaleAct.wholeRubles {Item : Type} (rubles : Nat) :
    SaleAct.fromKopecks (Item := Item) (rubles * 100) = .pay rubles := by
  simp [SaleAct.fromKopecks, Nat.mul_div_cancel _ (by decide : 0 < 100)]

namespace Sale

def delivery {Party Item Price : Type} (s : Sale Party Item Price) : Obligation Party (SaleAct Item) where
  debtor := s.seller
  creditor := s.buyer
  content := .perform (.transferOwnership s.item)

variable {Party Item : Type} (s : Sale Party Item)

def payment : Obligation Party (SaleAct Item) where
  debtor := s.buyer
  creditor := s.seller
  content := .perform (.pay s.priceRubles)

/-- Требование из одной из двух основных обязанностей этой сделки. -/
def PrincipalClaim (claimant respondent : Party) (requested : Content (SaleAct Item)) : Prop :=
  s.delivery.MatchesClaim claimant respondent requested ∨
  s.payment.MatchesClaim claimant respondent requested

/-- Вещь можно требовать в собственность по этой паре обязанностей ровно при этих условиях. -/
theorem deliveryClaim_iff (claimant respondent : Party) (item : Item) :
    s.PrincipalClaim claimant respondent (.perform (.transferOwnership item)) ↔
      claimant = s.buyer ∧ respondent = s.seller ∧ item = s.item := by
  simp [PrincipalClaim, delivery, payment, Obligation.MatchesClaim]

/-- Для требования цены стороны меняются ролями, а сумма должна совпасть с ценой. -/
theorem priceClaim_iff (claimant respondent : Party) (amount : Nat) :
    s.PrincipalClaim claimant respondent (.perform (.pay amount)) ↔
      claimant = s.seller ∧ respondent = s.buyer ∧ amount = s.priceRubles := by
  simp [PrincipalClaim, delivery, payment, Obligation.MatchesClaim]

/-- При разных сторонах покупатель не может потребовать от продавца уплаты покупной цены
по этим двум обязанностям. Возврат денег по иному основанию — отдельное требование. -/
theorem buyerCannotClaimPrice (different : s.buyer ≠ s.seller) :
    ¬ s.PrincipalClaim s.buyer s.seller (.perform (.pay s.priceRubles)) := by
  intro claim
  exact different ((s.priceClaim_iff _ _ _).mp claim).1

/-- Сарбаш, с. 13. Стороны действительным соглашением изменили только цену.
Берём состояние сделки после вступления соглашения в силу, до исполнения. -/
def withAgreedPrice (newPrice : Nat) : Sale Party Item :=
  { s with price := newPrice }

/-- Для любой вещи и любой пары лиц ответ на вопрос о требовании передачи тот же. -/
theorem priceChangePreservesDeliveryClaim (newPrice : Nat) (claimant respondent : Party)
    (item : Item) :
    (s.withAgreedPrice newPrice).PrincipalClaim claimant respondent
        (.perform (.transferOwnership item)) ↔
      s.PrincipalClaim claimant respondent (.perform (.transferOwnership item)) := by
  rw [deliveryClaim_iff, deliveryClaim_iff]
  rfl

/-- Продавец вправе требовать новую цену. Если она отличается от старой,
требование полной прежней цены как согласованной цены этой сделки исключено. -/
theorem priceChangeReplacesPriceClaim (newPrice : Nat) (changed : s.priceRubles ≠ newPrice) :
    (s.withAgreedPrice newPrice).PrincipalClaim s.seller s.buyer (.perform (.pay newPrice)) ∧
    ¬ (s.withAgreedPrice newPrice).PrincipalClaim s.seller s.buyer (.perform (.pay s.priceRubles)) := by
  simpa [priceClaim_iff, withAgreedPrice, priceRubles] using changed

end Sale
end Obligations
