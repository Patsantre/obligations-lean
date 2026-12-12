import Obligations.RecipientPayment
import Obligations.DatedDuty

/-! Сарбаш, гл. 2, § 7, с. 52–62. Кто предлагает исполнение, обязан ли
кредитор его принять и как меняется принадлежность требования по основной
сумме. Общий режим вне банкротства, без повторной уплаты одного долга. -/

namespace Obligations.ThirdPartyPayment
open PaymentAllocation DesignatedPayment PaymentComponents RecipientPayment

inductive Circumstance where
  | absent
  | existsButNotKnowable
  | creditorKnewOrShouldKnow
  deriving DecidableEq

inductive Performance where
  | money (debtorInDefault : Bool)
  | nonmonetary
  deriving DecidableEq

structure Offer313 where
  performance : Performance
  entrustment : Circumstance
  riskOfLosingRightOnLevy : Circumstance
  personalPerformanceRequired : Bool
  otherwiseProper : Bool
  deriving DecidableEq

def Offer313.overdueMoney (o : Offer313) : Bool :=
  o.performance == .money true

/-- Оцениваем предложение, если оно предъявлено самому кредитору или
управомоченному получателю. Возложение или угроза утраты своего права на имущество должника при
обращении взыскания устанавливаются как факты. Для права на предложение
части исполнения предполагается соблюдение ст. 311, если это требуется. -/
def Offer313.mustAccept (o : Offer313) : Bool :=
  o.otherwiseProper && !o.personalPerformanceRequired &&
    (o.overdueMoney || o.entrustment != .absent || o.riskOfLosingRightOnLevy != .absent)

/-- Просрочка из-за отказа от надлежащего предложения третьего лица.
Учитывается осведомлённость кредитора о возложении или риске по п. 20
Пленума № 54. Для просроченного денежного долга это условие не требуется. -/
def Offer313.creditorInDefault (o : Offer313) (refused : Bool) : Bool :=
  refused && o.mustAccept &&
    (o.overdueMoney || o.entrustment == .creditorKnewOrShouldKnow ||
      o.riskOfLosingRightOnLevy == .creditorKnewOrShouldKnow)

theorem personalPerformanceException (o : Offer313) (personal : o.personalPerformanceRequired = true)
    (refused : Bool) : o.mustAccept = false ∧ o.creditorInDefault refused = false := by
  simp [Offer313.mustAccept, Offer313.creditorInDefault, personal]

theorem overdueMoneyMustBeAccepted (o : Offer313) (money : o.performance = .money true)
    (proper : o.otherwiseProper = true) (substitutable : o.personalPerformanceRequired = false) :
    o.mustAccept = true ∧ o.creditorInDefault true = true := by
  simp [Offer313.mustAccept, Offer313.creditorInDefault, Offer313.overdueMoney, money, proper, substitutable]

example :
    let unknown : Offer313 := ⟨.nonmonetary, .existsButNotKnowable, .absent, false, true⟩
    let known := { unknown with entrustment := .creditorKnewOrShouldKnow }
    unknown.mustAccept = true ∧ unknown.creditorInDefault true = false ∧
      known.creditorInDefault true = true := ⟨rfl, rfl, rfl⟩

/-- По п. 21 Пленума № 54 последствия возложенного исполнения для третьего
лица и должника могут определяться их соглашением. В таком случае основание
и размер внутреннего требования устанавливаются по этому соглашению. -/
inductive InternalBasis where
  | statutoryTransfer
  | governedByAgreement
  | noStatutoryClaim

/-- Сарбаш, с. 58–59. Внутренние отношения установлены для данного
исполнения. Дарение предполагает заключённый договор дарения. -/
inductive SarbashBasis where
  | dischargesOwnDebt
  | agreedGift
  | independentUncompensatedInterest

def SarbashBasis.internal : SarbashBasis → InternalBasis
  | .dischargesOwnDebt | .agreedGift => .noStatutoryClaim
  | .independentUncompensatedInterest => .statutoryTransfer

inductive PayerPosition (Party Act : Type) where
  | statutoryClaim (claim : Option (DatedDuty Party Act))
  | consultAgreement

variable {Id Party Item : Type} {s : Sales Id Party Item} {t : Tender s}

structure ThirdPayment (t : Tender s) where
  file : PaymentFile t
  payer : Party
  distinctFromDebtor : payer ≠ s.buyer
  distinctFromCreditor : payer ≠ s.seller
  offer : Offer313
  isMoney : ∃ late, offer.performance = .money late
  internalBasis : InternalBasis

/-- Изменение принадлежности именно основной суммы одинаково для разных
способов исполнения. Стороны и срок берутся из исходной продажи. -/
def InternalBasis.principalPosition (basis : InternalBasis) (s : Sales Id Party Item)
    (side : Side) (payer : Party) (before after : Nat) : PayerPosition Party (SaleAct Item) :=
  match basis with
  | .governedByAgreement => .consultAgreement
  | .noStatutoryClaim => .statutoryClaim none
  | .statutoryTransfer =>
    let claim := Money.paymentDuty s.buyer payer SaleAct.fromKopecks (before - after)
    .statutoryClaim (claim.map fun duty => ⟨duty, (s.contract side).dueDay, .pending⟩)

/-- Платёж действительно совершён за покупателя. Определён договор,
в счёт которого он исполнен. По п. 5 ст. 313 учитываем перешедшую часть
именно основного долга. Иные составляющие требования остаются вне этого
расчёта. Предполагаем действительное исполнение и отсутствие судебного
решения, устраняющего переход. -/
def ThirdPayment.positionAt [DecidableEq Id] [DecidableEq Party] (p : ThirdPayment t) (day : Nat) :
    Except Unresolved (Receipt s × PayerPosition Party (SaleAct Item)) := do
  let receipt ← p.file.asOf day
  return (receipt, p.internalBasis.principalPosition s t.contract p.payer
    (p.file.opening.debt t.contract).principal (receipt.after.debt t.contract).principal)

theorem offerAloneDoesNotTransferPrincipal [DecidableEq Id] [DecidableEq Party]
    (p : ThirdPayment t) (day : Nat) (noReceipt : p.file.handover.visibleCredit day = none)
    (basis : p.internalBasis = .statutoryTransfer) :
    (p.positionAt day).map (fun (r, right) => (r.after, right)) =
      .ok (p.file.opening, .statutoryClaim none) := by
  simp [ThirdPayment.positionAt, PaymentFile.asOf, noReceipt, basis, bind, Except.bind,
    pure, Except.pure, Except.map, InternalBasis.principalPosition, Money.paymentDuty]

/-- В случае законного перехода к плательщику переходит лишь уменьшение
основного долга перед прежним кредитором. Если часть платежа пошла на
издержки или проценты, она не увеличивает эту величину. -/
theorem principalSplit (before : Debt) (paid : Nat) (priority : Priority) :
    let remaining := (before.settle paid priority).remaining.principal
    remaining + (before.principal - remaining) = before.principal := by
  have bound := remainingPrincipalBound before paid priority
  dsimp only
  omega

private def contracts : Sales Nat String Nat :=
  ⟨"продавец", "покупатель", ⟨1, 7, 120, 8, .unsecured⟩,
    ⟨2, 8, 120, 8, .unsecured⟩, by decide⟩

private def collection : Tender contracts :=
  ⟨.first, "получатель", { basis := .simplePaperFromAgent, identityProvedOn := some 8 }⟩

private def payment (authority : ProperRecipient.Authority) (basis : InternalBasis) :
    ThirdPayment collection where
  file := ⟨⟨contracts.opening, { costs := 2000 }, {}⟩,
    ⟨⟨9, 10000⟩, authority, none⟩⟩
  payer := "плательщик"
  distinctFromDebtor := by decide
  distinctFromCreditor := by decide
  offer := ⟨.money true, .creditorKnewOrShouldKnow, .absent, false, true⟩
  isMoney := ⟨true, rfl⟩
  internalBasis := basis

/-- У плательщика есть основание предложить 100 рублей за покупателя.
Это не даёт предъявителю бумаги права принять деньги за продавца.
При надлежащем получателе 20 идут на издержки и 80 на основной долг. -/
example :
    let result := (payment .authorized .statutoryTransfer).positionAt 9
    let lost := (payment .unauthorized .statutoryTransfer).positionAt 9
    let agreed := (payment .authorized .governedByAgreement).positionAt 9
    (payment .unauthorized .statutoryTransfer).offer.mustAccept = true ∧
    result.map (fun (r, right) => (r.after.prices.balances, right)) =
      .ok (⟨4000, 12000⟩, .statutoryClaim (some ⟨⟨"покупатель", "плательщик", .perform (.pay 80)⟩, 8, .pending⟩)) ∧
    lost.map (fun (r, right) => (r.after.prices.balances, right)) =
      .ok (⟨12000, 12000⟩, .statutoryClaim none) ∧
    agreed.map Prod.snd = .ok .consultAgreement := ⟨rfl, rfl, rfl, rfl⟩

end Obligations.ThirdPartyPayment
