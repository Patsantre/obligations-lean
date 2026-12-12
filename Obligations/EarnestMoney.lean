import Obligations.Security
import Obligations.SuretyExtinction

/-! Сарбаш, гл. 3, § 25, с. 197–201. Задаток по основному и предварительному
договорам. Суммы выражены в общей денежной единице. -/
namespace Obligations.EarnestMoney
open Surety (Moment)
open Security (Installments Position)
variable {Key Party Item : Type}

inductive Meaning where | earnest | advance | unclear deriving DecidableEq
inductive Kind where | noPayment | earnest | advance | unallocated deriving DecidableEq

structure Evidence where
  /-- Установленный общий письменный текст, включая принятую электронную
  переписку. Дата — момент доступности доказательства о назначении этих сумм. -/
  writing : Option (Moment × Meaning) := none
  /-- Результат оценки допустимых доказательств общей воли на момент выдачи,
  включая толкование спорного текста. Односторонняя помета этого не доказывает. -/
  finding : Option (Moment × Meaning) := none

def Evidence.writtenAt (e : Evidence) (now : Moment) : Bool :=
  e.writing.any (fun x => !now.before x.1)

def Evidence.meaningAt (e : Evidence) (now : Moment) : Meaning :=
  if let some (_,result) := e.finding.filter (fun x => !now.before x.1) then result
  else ((e.writing.filter fun x => !now.before x.1).map Prod.snd).getD .unclear

inductive Purpose (Key : Type) where
  | price
  /-- Предварительный договор юридически квалифицирован. Установлено,
  допускает ли специальный закон обеспечение задатком в данном случае. -/
  | conclude (main : Key) (allowed : Option Bool)
  deriving DecidableEq

inductive Issue where
  | record | specialLaw | wrongContract | parties | chronology | overpayment | disposition
  deriving DecidableEq

def classify (paid : Nat) (purpose : Purpose Key) (meaning : Meaning) : Except Issue Kind := do
  if paid = 0 then return .noPayment
  match purpose, meaning with
  | .price,.earnest => return .earnest
  | .price,_ => return .advance
  | .conclude _ (some true),.earnest => return .earnest
  | .conclude _ none,.earnest => throw .specialLaw
  | .conclude ..,_ => return .unallocated

theorem presumption (paid : Nat) (positive : 0 < paid) :
    classify paid (Purpose.price (Key := Key)) .unclear = .ok .advance := by
  simp [classify, Nat.ne_of_gt positive]
  rfl

inductive Posting where
  | underClause | ordinaryPrice | refundOfEarnest
  /-- Договор и момент выделяют одно окончательное неисполнение в деле. -/
  | earnestSanction (incident : Moment) | damagesForNonperformance (incident : Moment)
  deriving DecidableEq

/-- Идентификатор строки в выписке относится к одной проводке либо к одной
выделенной части. Установлены плательщик, которому вменена выдача, получатель
и связь с договором. Указание underClause ещё не доказывает характер задатка. -/
structure Payment (Key Party : Type) where
  contract : Key
  cash : Key
  payer : Party
  recipient : Party
  atTime : Moment
  amount : Nat
  posting : Posting
  deriving DecidableEq

inductive BoundParties where | both | giverOnly | takerOnly deriving DecidableEq

structure File (Key Party : Type) where
  contract : Key
  giver : Party
  taker : Party
  cash : Key
  purpose : Purpose Key
  preliminaryPromisors : BoundParties := .both
  evidence : Evidence := {}
  payments : List (Key × Payment Key Party) := []

def File.book [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (now : Moment) : Except Issue (List (Payment Key Party)) := do
  let mut seen := []
  for (id,row) in f.payments do
    if !now.before row.atTime then
      if let some old := seen.lookup id then
        if old != row then throw .record
      else seen := (id,row) :: seen
  return seen.map Prod.snd

def File.issued [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (book : List (Payment Key Party)) :=
  book.filter fun r => r.contract = f.contract && r.cash = f.cash && r.payer = f.giver &&
    r.recipient = f.taker && r.posting = .underClause && r.amount > 0

/-- Оба участника и предмет обеспеченного исполнения. Возвратная санкция
при нарушении определяется отдельно от величины основного долга. -/
structure SecurityFor (Key Party : Type) where
  contract : Key
  giver : Party
  taker : Party
  purpose : Purpose Key
  bound : BoundParties
  deriving DecidableEq

def SecurityFor.covers [DecidableEq Party] (s : SecurityFor Key Party) (party : Party) : Bool :=
  (s.bound != .takerOnly && party == s.giver) || (s.bound != .giverOnly && party == s.taker)

structure Qualification (Key Party : Type) where
  kind : Kind
  paid : Nat
  /-- Наличие установленного письменного текста. Его содержание
  может оставлять природу платежа спорной. -/
  hasWrittenText : Bool
  /-- Самостоятельное доказательственное значение именно выдачи задатка. -/
  evidenceOfConclusion : Option Key
  security : Option (SecurityFor Key Party)
  deriving DecidableEq

private def File.qualify [DecidableEq Party] (f : File Key Party) (paid : Nat) (now : Moment) :
    Except Issue (Qualification Key Party) := do
  if f.giver = f.taker then throw .parties
  let kind ← classify paid f.purpose (f.evidence.meaningAt now)
  let earnest := kind == .earnest
  let bound := match f.purpose with | .price => BoundParties.both | .conclude .. => f.preliminaryPromisors
  return ⟨kind,paid,f.evidence.writtenAt now,if earnest then some f.contract else none,
    if earnest then some ⟨f.contract,f.giver,f.taker,f.purpose,bound⟩ else none⟩

/-- Состав платежей на одну дату, оценка их первоначального назначения
по доказательствам, доступным на другую дату. -/
def File.assessThrough [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (issuedThrough knownAt : Moment) :
    Except Issue (Qualification Key Party) := do
  if knownAt.before issuedThrough then throw .chronology
  let rows := f.issued (← f.book issuedThrough)
  f.qualify (rows.foldl (fun n r => n + r.amount) 0) knownAt

/-- При фиксированном журнале позднейшая оценка доказательств может
изменить квалификацию всей выданной суммы. Для платежа в счёт цены
презумпция аванса действует при любой положительной сумме. -/
theorem File.priceAssessment [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (issued known : Moment) (rows : List (Payment Key Party)) (paid : Nat)
    (ordered : known.before issued = false) (book : f.book issued = .ok rows)
    (sum : (f.issued rows).foldl (fun n r => n + r.amount) 0 = paid)
    (parties : f.giver ≠ f.taker) (purpose : f.purpose = .price) :
    let secured := paid != 0 && f.evidence.meaningAt known == .earnest
    f.assessThrough issued known = .ok
      ⟨if paid = 0 then .noPayment else if secured then .earnest else .advance,
       paid,f.evidence.writtenAt known,if secured then some f.contract else none,
       if secured then some ⟨f.contract,f.giver,f.taker,.price,.both⟩ else none⟩ := by
  by_cases zero : paid = 0 <;> cases meaning : f.evidence.meaningAt known <;>
    simp [File.assessThrough,File.qualify,ordered,book,sum,parties,purpose,classify,zero,meaning,
      bind,Except.bind,pure,Except.pure] <;> rfl

def File.assess [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (now : Moment) :=
  f.assessThrough now now

/-- Заключение именно этой продажи и фактическая передача товара. Сроки
оплаты берутся из существующего графика цены; даты в графике календарные. -/
structure SaleRecord (Key Party Item : Type) where
  id : Key
  cash : Key
  sale : Sale Party Item
  formed : Option Moment
  delivered : Option Moment
  schedule : List RecipientPayment.AmountOnDay
  priceMatches : (schedule.map RecipientPayment.AmountOnDay.amount).foldl (· + ·) 0 = sale.priceRubles

/-- Для задатка будущего продавца возможны оговорка сторон, специальный
закон или иной вывод из отношений сторон (п. 26 Пленума ВС № 49). -/
inductive NonpayerRule where | ordinary | otherDisposition | interpretationRequired deriving DecidableEq

/-- Установлено, что возврат по соглашению уменьшает ранее зачтённую
сумму, либо он идёт лишь в счёт возможного возврата при сохранении базы. -/
inductive PriorRefund where | reducesEarnest | creditedAgainstReturn deriving DecidableEq

def withinIssued (refunds issues : List (Payment Key Party)) : Bool :=
  refunds.all fun r =>
    let given := issues.foldl (fun n x => if x.atTime.before r.atTime then n+x.amount else n) 0
    let back := refunds.foldl (fun n x => if !r.atTime.before x.atTime then n+x.amount else n) 0
    back ≤ given

inductive Destination where | price | giver | other deriving DecidableEq

def onConclusion (purpose : Purpose Key) (kind : Kind) (buyerPays : Bool) (rule : NonpayerRule) :
    Except Issue Destination :=
  match purpose, kind with
  | .price,_ => .ok .price
  | .conclude ..,.earnest =>
    if buyerPays then .ok .price else match rule with
      | .ordinary => .ok .giver
      | .otherDisposition => .ok .other
      | .interpretationRequired => .error .disposition
  | .conclude ..,_ => .ok .other

theorem priceSameForEarnestAndAdvance (rule : NonpayerRule) :
    onConclusion (Purpose.price (Key := Key)) .earnest true rule = .ok .price ∧
    onConclusion (Purpose.price (Key := Key)) .advance true rule = .ok .price := ⟨rfl,rfl⟩

structure SaleAccount (Key Party : Type) where
  /-- Квалификация первоначальной выдачи. После заключения основного договора
  обещание заключить его исполнено и удерживаемая для этого сумма равна нулю. -/
  qualification : Qualification Key Party
  /-- Сумма, отнесённая к цене именно в счёт спорной выдачи. -/
  creditFromClause : Nat
  remainingPrice : Option Nat
  /-- После передачи товара используется обычная позиция продажи из § 1. -/
  installments : Option (Position Key Party)
  heldForConclusion : Nat
  refundDue : Option (Obligation Party Nat)
  /-- Сумма, правовая судьба которой зависит от другого основания. -/
  otherDisposition : Nat

private def priceEntry (day amount : Nat) : RecipientPayment.AmountOnDay := ⟨day,amount⟩

/-- Проверка связи задатка с указанной продажей для исполнения и прекращения. -/
def File.saleGiverIsBuyer [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (s : SaleRecord Key Party Item) : Except Issue Bool := do
  let pre := match f.purpose with | .price => false | .conclude .. => true
  let target := match f.purpose with | .price => f.contract | .conclude main _ => main
  if target != s.id || f.cash != s.cash || (pre && f.contract = s.id) then throw .wrongContract
  if f.giver = f.taker then throw .parties
  let buyerPays := f.giver == s.sale.buyer && f.taker == s.sale.seller
  if !buyerPays && !(pre && f.giver == s.sale.seller && f.taker == s.sale.buyer) then throw .parties
  return buyerPays

/-- Один журнал для задатка, обычных платежей цены и реальных возвратов.
При заключении основной продажи зачёт происходит на дату заключения.
При исполнении основного договора в обычном порядке его собственный задаток
идёт в цену в день фактической выдачи. -/
def File.saleAccount [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (s : SaleRecord Key Party Item) (now : Moment) (nonpayer := NonpayerRule.ordinary)
    (priorRefund : Option PriorRefund := none) :
    Except Issue (SaleAccount Key Party) := do
  let book ← f.book now
  let issued := f.issued book
  let amount := issued.foldl (fun n r => n + r.amount) 0
  let q ← f.qualify amount now
  let pre := match f.purpose with | .price => false | .conclude .. => true
  let buyerPays ← f.saleGiverIsBuyer s
  let formed := s.formed.filter fun t => !now.before t
  let delivered := s.delivered.filter fun t => !now.before t
  let priceRows := book.filter fun r => r.contract = s.id && r.cash = s.cash &&
    r.payer = s.sale.buyer && r.recipient = s.sale.seller && r.posting = .ordinaryPrice && r.amount > 0
  let refunds := book.filter fun r => r.contract = f.contract && r.cash = f.cash &&
    r.payer = f.taker && r.recipient = f.giver && r.posting = .refundOfEarnest && r.amount > 0
  let early := refunds.filter fun r => !pre || buyerPays || formed.all (fun t => r.atTime.before t)
  let earlyAmount := early.foldl (fun n r => n+r.amount) 0
  if earlyAmount > 0 && (priorRefund.isNone || !withinIssued early issued) then throw .record
  let restored := if buyerPays && priorRefund = some .reducesEarnest then earlyAmount else 0
  let some signed := formed | do
    if delivered.isSome || !priceRows.isEmpty || (!pre && amount > 0) then throw .chronology
    let held := if q.kind = .earnest then amount-earlyAmount else 0
    return ⟨q,0,none,none,held,none,amount-earlyAmount-held⟩
  if delivered.any (·.before signed) || priceRows.any (fun r => r.atTime.before signed) ||
      issued.any (fun r => if pre then !r.atTime.before signed else r.atTime.before signed) then throw .chronology
  let mut ledger := priceRows.map fun r => priceEntry r.atTime.day r.amount
  let mut credited := 0
  let mut refundable := 0
  let mut other := 0
  match ← onConclusion f.purpose q.kind buyerPays nonpayer with
  | .price =>
    if pre then ledger := priceEntry signed.day amount :: ledger
    else ledger := (issued.map fun r => priceEntry r.atTime.day r.amount) ++ ledger
    credited := amount
  | .giver => refundable := amount
  | .other => other := amount
  let totalBack := refunds.foldl (fun n r => n + r.amount) 0
  let returned := if refundable > 0 then totalBack else totalBack-earlyAmount
  if returned > refundable then throw .record
  let restoredPrice := min credited restored
  let paid := Security.totalBy ledger now.day - restoredPrice
  if paid > s.sale.priceRubles then throw .overpayment
  let position := delivered.map fun t =>
    (Installments.ofSale s.sale s.id t.day s.schedule ledger s.priceMatches).positionAfterReturns now.day restoredPrice
  return ⟨q,credited-restoredPrice,some (s.sale.priceRubles-paid),position,0,
    Money.paymentDuty f.taker f.giver id (refundable-returned),other-earlyAmount⟩

end Obligations.EarnestMoney
