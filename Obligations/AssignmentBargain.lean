import Obligations.AssignmentForm

/-! Сарбаш, гл. 4, § 10, с. 231–234. Основание уступки, встречное
предоставление и отдельное распоряжение правом. -/
namespace Obligations.ClaimTransfer.Bargain
open Surety (Moment)
variable {Key Party Item Act : Type}

inductive Purpose (Key : Type) where | contract | convey (right : Key) deriving DecidableEq
/-- Время юридически действующего волеизъявления по одной редакции одного
документа (в том числе требуемая доставка); дата составления черновика его не заменяет. -/
structure Declaration (Key Party : Type) where
  deal : Key
  version : Key
  document : Key
  purpose : Purpose Key
  byParty : Party
  toParty : Party
  effective : Moment
  deriving DecidableEq

inductive Price where | fixed (amount : Nat) | usual deriving DecidableEq
inductive Basis (Item : Type) where
  | sale (currency : Item) (price : Price)
  /-- Установлены намерение одарить, согласие принять дар и допустимость дарения. -/
  | gift
  | exchange (item : Item) (units : Nat)
  /-- В условиях определена доля фактически полученного фондом исполнения. -/
  | proceeds (item : Item) (share : CollectionRule)

inductive Closing (Key : Type) where
  | underContract (clock : Future.Clock Key)
  | onFullPrice
  | separateAct (document : Key)
  deriving DecidableEq

structure Contract (Key Party Item : Type) where
  id : Key
  version : Key
  document : Key
  assignor : Party
  assignee : Party
  description : Future.Description Key Party Item
  basis : Basis Item
  closing : Closing Key := .underContract .onAvailability
  statute : Option (Key × Option (Future.Clock Key)) := none
  collections : CollectionRule := .all
  /-- Срок по условиям договора или установленному диспозитивному правилу. -/
  considerationDue : Option Moment := none

inductive Problem where
  | core (why : Issue) | future (why : Future.Problem) | form (why : Formality.Problem)
  | chronology | incompleteHistory | parties | priceEvidence | priceCondition | considerationEvidence
  | wrongPriceReceipt | orderEvidence | mixedUnits | classification | receiptEvidence
  deriving DecidableEq

private def earliest (xs : List Moment) : Option Moment :=
  xs.foldl (fun best x => if best.any (fun old => !x.before old) then best else some x) none

def Contract.mutual [DecidableEq Key] [DecidableEq Party] (c : Contract Key Party Item)
    (declarations : List (Declaration Key Party)) (document : Key) (purpose : Purpose Key) (cut : Moment)
    (fromTime : Option Moment := none) : Option Moment := do
  let items := declarations.filter (fun x => x.deal == c.id && x.version == c.version && x.document == document &&
    x.purpose == purpose && !cut.before x.effective && !fromTime.any x.effective.before)
  let whenSpoken := fun speaker recipient => earliest ((items.filter
    (fun x => x.byParty == speaker && x.toParty == recipient)).map Declaration.effective)
  return Future.later (← whenSpoken c.assignor c.assignee) (← whenSpoken c.assignee c.assignor)

structure Comparable (Key Item : Type) where
  deal : Key
  version : Key
  unit : Item
  /-- Установлена обычно взимаемая цена за аналогичное право в сравнимых обстоятельствах. -/
  amount : Nat
  comparable : Bool
  knownOn : Moment

structure PriceReceipt (Key Party Item : Type) where
  version : Key
  payer : Party
  payee : Party
  item : Item
  units : Nat
  /-- Поступление до заключения договора зачтено сторонами как аванс в его цену. -/
  advanceApplied : Bool := false
  deriving DecidableEq

structure Judgment (Key Party : Type) where
  deal : Key
  version : Key
  right : Key
  act : Key
  claimant : Party
  against : Party
  /-- Установленный судом момент перевода и дата, когда это стало известно. -/
  effective : Moment
  knownOn : Moment

structure Facts (Key Party Item : Type) where
  completeThrough : Moment
  declarations : List (Declaration Key Party) := []
  prices : List (Comparable Key Item) := []
  payments : List (Entry Key (PriceReceipt Key Party Item)) := []
  judgments : List (Judgment Key Party) := []

def Basis.unit : Basis Item → Option Item
  | .sale u _ | .exchange u _ | .proceeds u _ => some u
  | .gift => none

structure Consideration (Item : Type) where
  item : Option Item
  /-- none — требуется определить обычную цену. Для дарения известен нуль. -/
  total : Option Nat
  received : Nat := 0
  fullyPaidOn : Option Moment := none
  deriving DecidableEq

def Consideration.balance (p : Consideration Item) := p.total.map (· - p.received)
def Consideration.excess (p : Consideration Item) := p.total.map (fun total => p.received-total)

def Consideration.duty (p : Consideration Item) (debtor creditor : Party) (act : Item → Nat → Act) :
    Except Problem (Option (Obligation Party Act)) := do
  let some item := p.item | return none
  let some balance := p.balance | throw .priceEvidence
  return Money.paymentDuty debtor creditor (act item) balance

private def Contract.valuation [DecidableEq Key] [DecidableEq Item] (c : Contract Key Party Item)
    (f : Facts Key Party Item) (asOf : Moment) : Option Nat :=
  match c.basis with
  | .gift => some 0
  | .sale _ (.fixed n) | .exchange _ n => some n
  | .proceeds .. => none
  | .sale unit .usual =>
    let prices := (f.prices.filter (fun x => x.deal == c.id && x.version == c.version &&
      x.unit == unit && x.comparable && !asOf.before x.knownOn)).map Comparable.amount
    match prices.eraseDups with | [one] => some one | _ => none

/-- Проводки, отнесённые к цене конкретной редакции договора. Не совпавшие
с ней проводки отфильтрованы до проверки дубликатов и порядка. -/
def Contract.consideration [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Contract Key Party Item)
    (f : Facts Key Party Item) (agreed cut asOf : Moment) : Except Problem (Consideration Item) := do
  if asOf.before cut || cut.before agreed then throw .chronology
  if f.completeThrough.before asOf then throw .incompleteHistory
  let amount := c.valuation f asOf
  let mut result : Consideration Item := ⟨c.basis.unit,amount,0,if amount == some 0 then some agreed else none⟩
  let rows := f.payments.filter (fun row => row.event.version == c.version)
  for row in ← (rowsThrough c.id ⟨0,0⟩ cut rows true).mapError Problem.core do
    let r := row.event
    if row.time.before agreed && !r.advanceApplied then continue
    if r.payer != c.assignee || r.payee != c.assignor || result.item != some r.item then throw .wrongPriceReceipt
    let paid := result.received+r.units
    let full := if amount.any (· ≤ paid) then result.fullyPaidOn.orElse (fun _ => some (Future.later agreed row.time))
                else none
    result := {result with received := paid,fullyPaidOn := full}
  return result

inductive Instrument where | contract | paidPrice | bilateralAct | court | waitingForAct | waitingForPrice | priceUnknown | statute
  deriving DecidableEq

structure Release (Key : Type) where
  instrument : Instrument
  clock : Future.Clock Key
  deriving DecidableEq

/-- В этой выписке решение суда уже вступило в силу. До установленной им
даты уклонение от подписания акта само по себе ещё не передаёт право. -/
def Contract.release [DecidableEq Key] [DecidableEq Party] (c : Contract Key Party Item) (f : Facts Key Party Item)
    (right : Key) (agreed cut asOf : Moment) (p : Consideration Item) : Except Problem (Release Key) := do
  if c.statute.isSome then return ⟨.statute,.onAvailability⟩
  match c.closing with
  | .underContract clock => return ⟨.contract,clock⟩
  | .onFullPrice =>
    unless c.basis matches .sale .. do throw .priceCondition
    if p.total.isNone then return ⟨.priceUnknown,.awaitingCondition⟩
    return match p.fullyPaidOn with
      | some stamp => ⟨.paidPrice,.notBefore stamp⟩ | none => ⟨.waitingForPrice,.awaitingCondition⟩
  | .separateAct document =>
    let signed := c.mutual f.declarations document (.convey right) cut (some agreed)
    let orders := f.judgments.filter (fun j => j.deal == c.id && j.version == c.version && j.act == document &&
      j.right == right && j.claimant == c.assignee && j.against == c.assignor && !asOf.before j.knownOn && !cut.before j.effective)
    if orders.any (fun j => j.effective.before agreed || j.knownOn.before j.effective) then throw .orderEvidence
    let stamps := (orders.map Judgment.effective).eraseDups
    if stamps.length > 1 then throw .orderEvidence
    match signed,stamps.head? with
    | none,none => return ⟨.waitingForAct,.awaitingCondition⟩
    | some a,none => return ⟨.bilateralAct,.notBefore a⟩
    | none,some j => return ⟨.court,.notBefore j⟩
    | some a,some j => return if j.before a then ⟨.court,.notBefore j⟩ else ⟨.bilateralAct,.notBefore a⟩

end Obligations.ClaimTransfer.Bargain
