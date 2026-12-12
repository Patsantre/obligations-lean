import Obligations.DamageSources

/-! Сарбаш, гл. 5, § 2, с. 261–263. Один однородный остаток исполнения.
Цена по сделке приводится к той же валюте, единице и сопоставимым условиям. -/
namespace Obligations.Damages.Cover
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {Key Party Item Act : Type}

inductive Side where | buy | sell deriving DecidableEq

structure Ending (Key Party : Type) where
  ref : Ref Key Party
  /-- Установленный юридический момент досрочного прекращения. -/
  effective : Moment
  known : Moment
  causedByBreach : Evidence

structure Lot (Key : Type) where
  item : Key
  place : Key
  currency : Key
  units : Nat
  price : Nat
  side : Side

structure Deal (Key Party : Type) where
  ref : Ref Key Party
  id : Key
  customer : Party
  supplier : Party
  agreed : Moment
  known : Moment
  comparable : Evidence
  /-- Установленная связь сделки с заменой исполнения по указанному
  нарушению, включая сделку до прекращения исходного договора. -/
  replaces : Evidence
  item : Key
  currency : Key
  units : Nat
  unitPrice : Nat
  deriving DecidableEq

structure Spot (Key : Type) where
  item : Key
  place : Key
  currency : Key
  atTime : Moment
  known : Moment
  unitPrice : Nat

/-- Доступная кредитору альтернатива для той же замещающей покупки.
Учитывается лишь объём, который действительно можно было приобрести. -/
structure EarlierOffer (Key Party : Type) where
  ref : Ref Key Party
  item : Key
  currency : Key
  creditorLearned : Moment
  opens : Moment
  expires : Moment
  reasonableThrough : Moment
  termsKnown : Moment
  units : Nat
  unitPrice : Nat
  extraCost : Nat
  reasonableAndFeasible : Evidence
  omitted : Evidence

/-- Экономия за вычетом дополнительных затрат. Вывод о разумности и решение
суда уменьшить ответственность остаются самостоятельными. -/
def EarlierOffer.comparison [DecidableEq Key] [DecidableEq Party] (o : EarlierOffer Key Party)
    (purchase : Deal Key Party) (cut asOf : Moment) : Except (Issue Key) (CreditorConduct.Reason × Nat) := do
  if o.ref != purchase.ref || purchase.customer != o.ref.creditor || purchase.supplier == o.ref.debtor ||
      purchase.customer == purchase.supplier || o.currency != purchase.currency || o.item != purchase.item then throw .scope
  if asOf.before cut || o.expires.before o.opens || purchase.known.before purchase.agreed then throw .chronology
  if cut.before purchase.agreed || asOf.before o.termsKnown || asOf.before purchase.known then throw (.factNeeded purchase.id)
  let first := if o.opens.before o.creditorLearned then o.creditorLearned else o.opens
  let accessible := !(o.expires.before first || o.reasonableThrough.before first || purchase.agreed.before first)
  let count := min o.units purchase.units
  let avoided := count*purchase.unitPrice-(count*o.unitPrice+o.extraCost)
  let eligible := [purchase.replaces.atTime asOf,purchase.comparable.atTime asOf]
  if eligible.contains none && !eligible.contains (some false) then throw (.factNeeded purchase.id)
  let net := if accessible && !eligible.contains (some false) then avoided else 0
  let mut known := ClaimTransfer.Future.later o.termsKnown purchase.known
  for fact in [purchase.comparable,purchase.replaces] do
    if let .decided _ time := fact then
      if !asOf.before time then known := ClaimTransfer.Future.later known time
  return (.couldMitigate o.reasonableAndFeasible o.omitted (.decided (net > 0) known),net)

structure AlternativePlace (Key : Type) where
  place : Key
  noLocalPrice : Evidence
  reasonable : Evidence
  /-- Дополнительные расходы на единицу по сравнению с исходным местом,
  без повторного включения этих же затрат в прочие убытки. -/
  extraPerUnit : Nat

inductive Method where
  | current
  | deals (marketForRemainder : Bool)
  deriving DecidableEq

structure Prices (Key Party : Type) where
  /-- По выбранному объёму собраны все сопоставимые замещающие сделки. -/
  completeThrough : Moment
  deals : List (Deal Key Party) := []
  spots : List (Spot Key) := []
  fallback : Option (AlternativePlace Key) := none
  /-- Суд установил сумму, на которую кредитор увеличил убытки либо
  которую мог разумно предотвратить. Отсутствие такого вывода само по
  себе не опровергает презумпцию добросовестности и разумности. -/
  avoidable : Option (Ref Key Party × Method × Moment × Nat) := none

structure Result where
  units : Nat := 0
  coveredByDeal : Nat := 0
  coveredByMarket : Nat := 0
  originalValue : Nat := 0
  replacementValue : Nat := 0
  additionalCosts : Nat := 0
  difference : Nat := 0
  alreadyExcluded404 : Nat := 0
  deriving DecidableEq

def Prices.spot [DecidableEq Key] (p : Prices Key Party) (lot : Lot Key) (stamp asOf : Moment) :
    Except (Issue Key) (Nat × Nat) := do
  let atPlace := fun place => ((p.spots.filter (fun q => q.item == lot.item && q.place == place &&
    q.currency == lot.currency && q.atTime == stamp && !asOf.before q.known)).map Spot.unitPrice).eraseDups
  match atPlace lot.place with
  | [price] => return (price,0)
  | [] =>
    let some alt := p.fallback | throw (.marketEvidence lot.item)
    if alt.place == lot.place || alt.noLocalPrice.atTime asOf != some true || alt.reasonable.atTime asOf != some true then
      throw (.marketEvidence lot.item)
    let [price] := atPlace alt.place | throw (.marketEvidence lot.item)
    return (price,alt.extraPerUnit)
  | _ => throw (.marketEvidence lot.item)

/-- На уже прекращённую часть договора. Несколько сделок образуют одну
сумму, включая экономию на отдельных единицах того же исполнения. -/
def difference [DecidableEq Key] [DecidableEq Party] (b : Breach Key Party) (ending : Ending Key Party)
    (lot : Lot Key) (p : Prices Key Party) (method : Method) (cut asOf : Moment) : Except (Issue Key) Result := do
  if ending.ref != b.ref then throw .scope
  if asOf.before cut || ending.known.before ending.effective then throw .chronology
  if cut.before ending.effective then return {}
  if asOf.before ending.known then throw (.factNeeded b.ref.contract)
  let some caused := ending.causedByBreach.atTime asOf | throw (.factNeeded b.ref.episode)
  if !caused || b.liability == .excused then return {}
  if ending.effective.before b.ref.occurred then throw .chronology
  if b.liability == .unknown then throw .liabilityEvidence
  if lot.units == 0 then return {}
  let mut qty := 0
  let mut value := 0
  if p.completeThrough.before cut then throw .incomplete
  let mut seen := []
  for x in p.deals do
    if x.ref != b.ref || cut.before x.agreed then continue
    if asOf.before x.known then throw (.factNeeded x.id)
    if x.known.before x.agreed then throw .chronology
    if let some prev := seen.find? (fun (y : Deal Key Party) => y.id == x.id) then
      if x != prev then throw (.conflictingEntry x.id)
      continue
    seen := x :: seen
    let linked := x.replaces.atTime asOf
    let comparable := x.comparable.atTime asOf
    if linked == some false || comparable == some false then continue
    if linked.isNone || comparable.isNone then throw (.factNeeded x.id)
    let (who,other) := match lot.side with
      | .buy => (x.customer,x.supplier)
      | .sell => (x.supplier,x.customer)
    if who != b.ref.creditor || other == who || other == b.ref.debtor ||
        x.currency != lot.currency || x.item != lot.item then throw .scope
    if x.agreed.before b.ref.occurred then throw .chronology
    qty := qty+x.units
    if lot.units < qty then throw .scope
    value := value+x.units*x.unitPrice
  if method == .current && qty > 0 then throw .replacementExists
  let current := if method == .deals false then 0 else lot.units-qty
  let (spot,extra) ← if current > 0 then p.spot lot ending.effective asOf else pure (0,0)
  value := value+current*spot
  let costs := current*extra
  let original := (qty+current)*lot.price
  let gross := if lot.side == .buy then value+costs-original else original+costs-value
  let mut net := gross
  if let some (r,reviewed,known,n) := p.avoidable then
    if r != b.ref then throw .scope
    if reviewed == method && !asOf.before known then net := gross-n
  return ⟨lot.units,qty,current,original,value,costs,net,gross-net⟩

structure WorkPrice (Key : Type) where
  contract : Key
  work : Key
  payment : Key
  count : Nat
  unitPrice : Nat
  /-- Часть полной цены, уже зачтённая до открытия исходного требования. -/
  creditedBeforeOpening : Nat := 0

/-- Объём и цена на выбранную границу. Для расчёта до и после прекращения
и для исполнения за счёт должника используется один график работ. -/
def workLotAt [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (c : ContractTransfer.Case Key Party Item) (b : Breach Key Party) (atTime : Moment)
    (terms : WorkPrice Key) (site : Key) (catalog : Item → Key) (asOf : Moment) (beforeEvent := true) :
    Except (SourceIssue Key) (Lot Key) := do
  if c.source.contract != b.ref.contract || c.source.counterparty != b.ref.creditor then throw .identity
  let some w := c.source.duties.find? (·.source.claim.id == b.ref.duty) | throw .identity
  if terms.contract != b.ref.contract || terms.work != b.ref.duty then throw .identity
  let some p := c.source.credits.find? (·.origin.claim.id == terms.payment) | throw .identity
  if w.source.claim.monetary || !p.origin.claim.monetary || !w.source.includeOpening then throw .identity
  let n := w.source.claim.quantity
  if n == 0 || terms.count != n || p.origin.claim.quantity + terms.creditedBeforeOpening != n * terms.unitPrice then throw .identity
  let report ← (c.statement atTime asOf).mapError SourceIssue.contract
  let some row := report.duties.find? (·.id == b.ref.duty) | throw .identity
  let debtor ← match row.mode with
    | some .originalOnly => pure c.source.leaving
    | some .replacement => pure c.agreement.ref.incoming
    | _ => throw SourceIssue.pluralDebtors
  if debtor != b.ref.debtor then throw .subsequentTransfer
  -- Операция с той же отметкой требует установить порядок событий.
  if beforeEvent && row.credited.any (fun x => x.1 == atTime) then throw .history
  return ⟨catalog w.source.claim.item,site,catalog p.origin.claim.item,row.remaining,terms.unitPrice,.buy⟩

/-- Остаток работ непосредственно перед прекращением. Полная цена и число
одинаково оплачиваемых секций взяты из исходного договора. Возврат аванса
и расчёт цены уже принятых работ — отдельные требования. -/
def workLot [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (c : ContractTransfer.Case Key Party Item) (b : Breach Key Party) (ending : Ending Key Party)
    (terms : WorkPrice Key) (site : Key) (catalog : Item → Key) (asOf : Moment) :
    Except (SourceIssue Key) (Lot Key) := do
  if ending.ref != b.ref then throw .identity
  workLotAt c b ending.effective terms site catalog asOf

/-- Иные доказанные потери сохраняются в том же деле. Каждая единица
разницы цен учитывается один раз. -/
def award [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (b : Breach Key Party) (head : Key)
    (ending : Ending Key Party) (lot : Lot Key) (p : Prices Key Party) (method : Method) (cut asOf : Moment)
    (pay : Key → Nat → Act) : Except (Issue Key) (Award Party Act) := do
  if f.ref != b.ref || lot.currency != f.market.currency || f.heads.any (·.id == head) then throw .scope
  let diff ← difference b ending lot p method cut asOf
  if diff.difference == 0 && diff.alreadyExcluded404 == 0 &&
      !f.creditorConduct.any (fun r => r.target == .head head) then return ← f.award (some b) cut asOf pay
  let loss : Head Key := ⟨head,ending.effective,.decided true asOf,.actual (.established diff.difference asOf)⟩
  {f with heads := loss :: f.heads,prior404 := (head,diff.alreadyExcluded404) :: f.prior404}.award (some b) cut asOf pay

/-- Для полного прекращения оставшихся работ. До прекращения сохраняется
первичное требование. Для убытков состав и размер незавершённой работы
фиксируются при прекращении, а последующие сделки читаются к дате среза. -/
def workClaim [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : ContractTransfer.Case Key Party Item)
    (f : File Key Party) (ending : Ending Key Party) (terms : WorkPrice Key) (head : Key) (catalog : Item → Key)
    (p : Prices Key Party) (method : Method) (cut asOf : Moment)
    (responsibility : Ref Key Party → Penalty.Liability) (pay : Key → Nat → Act) :
    Except (SourceIssue Key) (Nat × Award Party Act) := do
  if f.ref != ending.ref || f.ref.contract != c.source.contract then throw .identity
  if ending.known.before ending.effective then throw (.damages .chronology)
  let report ← (c.statement cut asOf).mapError SourceIssue.contract
  let some atCut := report.duties.find? (·.id == f.ref.duty) | throw .identity
  let ended := !cut.before ending.effective
  if ended && asOf.before ending.known then throw (.damages (.factNeeded f.ref.contract))
  let b ← workDelay c f.ref.duty f.ref.episode (if ended then ending.effective else cut) asOf responsibility
  let ordinary := fun () => (f.award b cut asOf pay).mapError SourceIssue.damages
  if !ended then return (atCut.remaining,← ordinary ())
  let some breach := b | return (0,← ordinary ())
  let lot ← workLot c breach ending terms f.market.place catalog asOf
  if lot.units != atCut.remaining then throw .history
  return (0,← (award f breach head ending lot p method cut asOf pay).mapError SourceIssue.damages)

end Obligations.Damages.Cover
