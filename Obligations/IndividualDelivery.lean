import Obligations.PerformanceAfterLiability
import Obligations.PerformanceAtDebtorExpense

/-! Сарбаш, гл. 5, § 7, с. 277–279. Отобрание индивидуальной вещи и
конкуренция несовместимых обязательственных требований к одному должнику. -/
namespace Obligations.Damages.IndividualDelivery
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
open PerformanceAfterLiability (Matter)
variable {Key Party Act : Type}

inductive Right where | real (title : AtDebtorExpense.Title) | paidUse deriving DecidableEq
inductive Temporary where | lease | gratuitousUse | custody deriving DecidableEq

inductive Holding (Key Party : Type) where
  | debtor | absent
  | temporary (holder : Party) (basis : Temporary)
  /-- Установлены и передача вещи, и возникновение вещного права, включая
  требуемую регистрацию. fulfilled указывает конкретное зачтённое исполнение. -/
  | conveyed (holder : Party) (right : AtDebtorExpense.Title) (fulfilled : Option (Ref Key Party))
  deriving DecidableEq

structure Change (Key Party : Type) where
  thing : Key
  debtor : Party
  atTime : Moment
  known : Moment
  state : Holding Key Party
  deriving DecidableEq

inductive Origin where
  | exact (date known : Moment)
  /-- Суд установил интервал возникновения обязательства и невозможность
  более точного датирования. -/
  | interval (earliest latest known : Moment)
  | awaitingEvidence
  deriving DecidableEq

inductive FilingKind where | delivery | damages | demandLetter deriving DecidableEq
structure Filing (Key Party : Type) where
  ref : Ref Key Party
  byParty : Party
  against : Party
  kind : FilingKind
  filed : Moment
  counts : Evidence

structure Election (Party : Type) where
  byParty : Party
  effective : Moment
  /-- В данной позиции действителен выбор убытков взамен передачи. -/
  established : Evidence

structure Claim (Key Party Act : Type) where
  thing : Key
  right : Right
  matter : Matter Key Party Act
  arose : Origin
  /-- Установлены индивидуализация вещи и применимость ст. 398 к этому притязанию. -/
  applicable : Evidence
  /-- При занятой третьим лицом вещи для иных требований, кроме приобретения
  собственности, совместимость устанавливается в конкретном деле. -/
  compatibleWithOccupancy : Evidence := .pending
  /-- Судьба первоначального притязания после подтверждённой передачи
  третьему лицу и позднейшего возврата вещи в сферу должника. -/
  afterReturn : Evidence := .pending
  damagesInstead : Option (Election Party) := none
  /-- Статьи, покрывающие стоимость самого неполученного исполнения. -/
  substituteHeads : List Key := []
  substitutePayments : List Key := []

structure Roster (Key Party Act : Type) where
  thing : Key
  debtor : Party
  completeThrough : Moment
  initial : Holding Key Party
  changes : List (Change Key Party) := []
  /-- Одновременно заявляемые, взаимно исключающие требования на эту вещь. -/
  claims : List (Claim Key Party Act)
  filings : List (Filing Key Party) := []

inductive Issue (Key : Type) where
  | scope | chronology | incomplete | conflictingPossession
  | proof (id : Key) | prior (why : PerformanceAfterLiability.Issue Key) | damages (why : Damages.Issue Key)
  deriving DecidableEq

inductive Outcome (Party : Type) where
  | preferred (joinHolder : Option Party)
  | anotherCreditor | priorityOpen | notApplicable | notOutstanding | released | alreadyDelivered
  | damagesChosen | unavailable | propertyPassed
  deriving DecidableEq

private def earlier (a b : Moment) := if a.before b then a else b
private def later (a b : Moment) := if a.before b then b else a

private def Roster.holding [DecidableEq Key] [DecidableEq Party] (r : Roster Key Party Act)
    (cut asOf : Moment) : Except (Issue Key) (Holding Key Party) := do
  let xs := r.changes.filter (fun x => x.thing == r.thing && x.debtor == r.debtor && !cut.before x.atTime)
  let some first := xs.head? | return r.initial
  let latest := xs.foldl (fun s x => later s x.atTime) first.atTime
  let states := xs.filter (·.atTime == latest)
  if states.any (fun x => x.known.before x.atTime) then throw .chronology
  if states.any (fun x => asOf.before x.known) then throw (.proof r.thing)
  let [s] := (states.map Change.state).eraseDups | throw .conflictingPossession
  return s

/-- Юридически состоявшаяся передача по прежнему обязательству сохраняется
в истории и при последующем изменении места нахождения вещи. -/
private def Roster.conveyance [DecidableEq Key] [DecidableEq Party] (r : Roster Key Party Act)
    (ref : Ref Key Party) (right : Right) (origin : Origin) (cut asOf : Moment) (onlyFulfilled := false) :
    Except (Issue Key) (Option (Outcome Party)) := do
  let changes := r.changes.filter (fun x => x.thing == r.thing && x.debtor == r.debtor && !cut.before x.atTime)
  let lower := match origin with
    | .exact date known | .interval date _ known => if asOf.before known then none else some date
    | .awaitingEvidence => none
  let mut states := [r.initial]
  for x in changes do
    if let .conveyed _ _ fulfilled := x.state then
      if onlyFulfilled && fulfilled != some ref then continue
      if lower.any (fun lo => x.atTime.before lo) then
        if fulfilled == some ref then throw .chronology
        continue
      if x.known.before x.atTime then throw .chronology
      if asOf.before x.known then throw (.proof r.thing)
      if changes.any (fun y => y.atTime == x.atTime && y.state != x.state) then throw .conflictingPossession
      states := x.state :: states
  let mut passed := false
  let mut delivered := false
  for state in states do
    if let .conveyed who title fulfilled := state then
      if who == r.debtor then throw .scope
      passed := true
      if let some named := fulfilled then
        if named.debtor != r.debtor || named.creditor != who then throw .scope
        if named == ref then
          if right != .real title then throw .scope
          delivered := true
  return if delivered then some .alreadyDelivered else if passed then some .propertyPassed else none

private def Claim.wantsMoney [DecidableEq Party] (c : Claim Key Party Act) (cut asOf : Moment) :
    Except (Issue Key) Bool := do
  let some e := c.damagesInstead | return false
  let r := c.matter.file.ref
  if e.byParty != r.creditor || cut.before e.effective then return false
  if e.effective.before r.occurred then throw .chronology
  if let .decided true known := e.established then
    if known.before e.effective then throw .chronology
  (e.established.atTime asOf).elim (.error (.proof r.duty)) pure

private def Claim.obstacle [DecidableEq Key] [DecidableEq Party] [DecidableEq Act]
    (c : Claim Key Party Act) (give : Right → Key → Option Act) (cut asOf : Moment) : Except (Issue Key) (Option (Outcome Party)) := do
  let m := c.matter
  let ref := m.file.ref
  let p := m.performance.obligation
  let some act := give c.right c.thing | throw .scope
  if c.matter.principalDuty != ref.duty || p.duty.debtor != ref.debtor || p.duty.creditor != ref.creditor ||
      p.duty.content != .perform act then throw .scope
  if cut.before ref.occurred || cut.day < p.dueDay then return some .notOutstanding
  if let .fulfilled event := p.history then
    if event.day ≤ cut.day then return some .alreadyDelivered
  let some applies := c.applicable.atTime asOf | throw (.proof ref.duty)
  if !applies then return some .notApplicable
  if ← c.wantsMoney cut asOf then return some .damagesChosen
  let current := {m with performance := {m.performance with asOf := cut.day}}
  let s ← (current.status cut asOf).mapError Issue.prior
  if s != .retained then return some .released
  return none

private structure Bounds where
  low : Moment
  high : Moment
  final : Bool

private def Claim.bounds (c : Claim Key Party Act) (asOf : Moment) : Except (Issue Key) Bounds := do
  let breach := c.matter.file.ref.occurred
  let pending : Bounds := ⟨⟨0,0⟩,breach,false⟩
  match c.arose with
  | .awaitingEvidence => return pending
  | .exact date known =>
    if known.before date || breach.before date then throw .chronology
    return if asOf.before known then pending else ⟨date,date,true⟩
  | .interval lo hi known =>
    if hi.before lo || known.before hi || breach.before hi then throw .chronology
    return if asOf.before known then pending else ⟨lo,hi,true⟩

private def Roster.firstFiling [DecidableEq Key] [DecidableEq Party] (r : Roster Key Party Act)
    (ref : Ref Key Party) (cut asOf : Moment) : Except (Issue Key) (Option Moment × Option Moment) := do
  let xs := r.filings.filter (fun x => x.ref == ref && x.byParty == ref.creditor && x.against == ref.debtor &&
    x.kind == .delivery && !cut.before x.filed && !x.filed.before ref.occurred)
  let mut first := none
  let mut possible := none
  for x in xs do
    let add := fun f => some ((f : Option Moment).elim x.filed (earlier x.filed))
    match x.counts.atTime asOf with
    | some true =>
      if let .decided _ known := x.counts then
        if known.before x.filed then throw .chronology
      first := add first
    | some false => pure ()
    | none => possible := add possible
  return (first,possible)

private def classify [DecidableEq Party] (owners : List Party) (who : Party) (holder : Option Party) : Outcome Party :=
  if owners.all (· == who) && !owners.isEmpty then .preferred holder
  else if owners.contains who then .priorityOpen else .anotherCreditor

private def Roster.rank [DecidableEq Key] [DecidableEq Party] [DecidableEq Act]
    (r : Roster Key Party Act) (target : Claim Key Party Act) (give : Right → Key → Option Act)
    (holder : Option Party) (cut asOf : Moment) : Except (Issue Key) (Outcome Party) := do
  let mut live := []
  let mut refs := []
  for c in r.claims do
    let ref := c.matter.file.ref
    if c.thing != r.thing || ref.debtor != r.debtor then continue
    if refs.contains ref then throw .scope
    refs := ref :: refs
    if (← c.obstacle give cut asOf).isSome then continue
    if let some old ← r.conveyance ref c.right c.arose cut asOf then
      if old == .alreadyDelivered then continue
      let some retained := c.afterReturn.atTime asOf | throw (.proof ref.duty)
      if !retained then continue
    if holder.isSome && c.right != .real .ownership then
      let some compatible := c.compatibleWithOccupancy.atTime asOf | throw (.proof ref.duty)
      if !compatible then continue
    live := (c,← c.bounds asOf) :: live
  let candidates := live.filter (fun x => !live.any (fun y => y.2.high.before x.2.low))
  let owners := candidates.map (fun x => x.1.matter.file.ref.creditor)
  let who := target.matter.file.ref.creditor
  let byCreation := classify owners who holder
  if byCreation != .priorityOpen then return byCreation
  if candidates.any (fun x => !x.2.final) then throw (.proof r.thing)
  let mut filed := []
  let mut pending := []
  for (c,_) in candidates do
    let (confirmed,possible) ← r.firstFiling c.matter.file.ref cut asOf
    let owner := c.matter.file.ref.creditor
    if let some stamp := confirmed then filed := (owner,stamp) :: filed
    if let some stamp := possible then pending := (owner,stamp) :: pending
  let some first := filed.head? | do
    if !pending.isEmpty then throw (.proof r.thing)
    return .priorityOpen
  let minDate := filed.foldl (fun d x => earlier d x.2) first.2
  let leading := (filed.filter (·.2 == minDate)).map Prod.fst
  let result := classify leading who holder
  for (owner,date) in pending do
    let alternative := if date.before minDate then classify [owner] who holder
      else if date == minDate then classify (owner :: leading) who holder else result
    if alternative != result then throw (.proof r.thing)
  return result

private def Roster.findClaim [DecidableEq Key] [DecidableEq Party] (r : Roster Key Party Act)
    (ref : Ref Key Party) : Except (Issue Key) (Claim Key Party Act) := do
  let [c] := r.claims.filter (fun x => x.thing == r.thing && x.matter.file.ref == ref) | throw .scope
  if ref.debtor != r.debtor then throw .scope
  return c

def Roster.assess [DecidableEq Key] [DecidableEq Party] [DecidableEq Act]
    (r : Roster Key Party Act) (ref : Ref Key Party) (give : Right → Key → Option Act) (cut asOf : Moment) :
    Except (Issue Key) (Outcome Party) := do
  if asOf.before cut then throw .chronology
  if r.completeThrough.before cut then throw .incomplete
  let c ← r.findClaim ref
  if let some status ← c.obstacle give cut asOf then
    if status == .damagesChosen && (← r.conveyance ref c.right c.arose cut asOf) == some .alreadyDelivered then
      return .alreadyDelivered
    return status
  let history ← r.conveyance ref c.right c.arose cut asOf
  if history == some .alreadyDelivered then return .alreadyDelivered
  let holding ← r.holding cut asOf
  if history == some .propertyPassed && !(holding matches .conveyed ..) then
    let some retained := c.afterReturn.atTime asOf | throw (.proof ref.duty)
    if !retained then return .propertyPassed
  match holding with
  | .absent => return .unavailable
  | .conveyed .. => return .propertyPassed
  | .temporary who _ =>
    if who == r.debtor then throw .scope
    if c.right != .real .ownership then
      let some ok := c.compatibleWithOccupancy.atTime asOf | throw (.proof ref.duty)
      if !ok then return .unavailable
    r.rank c give (some who) cut asOf
  | .debtor => r.rank c give none cut asOf

/-- Преимущество по ст. 398 соединяется с общими условиями понуждения
по ст. 308.3. Содержание и стороны требования остаются договорными. -/
def Roster.MayObtain [DecidableEq Key] [DecidableEq Party] [DecidableEq Act]
    (r : Roster Key Party Act) (c : Claim Key Party Act) (give : Right → Key → Option Act)
    (cut asOf : Moment) : Prop :=
  let duty := c.matter.performance.obligation.duty
  let current := {c.matter.performance with asOf := cut.day}
  c ∈ r.claims ∧ (∃ joined, r.assess c.matter.file.ref give cut asOf = .ok (.preferred joined)) ∧
    current.MayDemandInKind duty.creditor duty.debtor duty.content

theorem noOriginalOrderAfterThirdPartyTitle [DecidableEq Key] [DecidableEq Party] [DecidableEq Act]
    (r : Roster Key Party Act) (c : Claim Key Party Act) (give : Right → Key → Option Act)
    (cut asOf : Moment) (passed : r.assess c.matter.file.ref give cut asOf = .ok .propertyPassed) :
    ¬ r.MayObtain c give cut asOf := by
  rintro ⟨_,⟨holder,elected⟩,_⟩
  rw [passed] at elected
  cases elected

/-- При требовании вещи возмещаются самостоятельные потери, например из-за
задержки. При действительном выборе убытков взамен вещи расчёт включает
также доказанную стоимость утраченного исполнения. -/
def Roster.money {PaymentAct : Type} [DecidableEq Key] [DecidableEq Party] (r : Roster Key Party Act) (ref : Ref Key Party)
    (cut asOf : Moment) (pay : Key → Nat → PaymentAct) : Except (Issue Key) (Award Party PaymentAct) := do
  if asOf.before cut then throw .chronology
  if r.completeThrough.before cut then throw .incomplete
  let c ← r.findClaim ref
  let m := c.matter
  let f := m.file
  if ref != m.breach.ref || m.contract != ref.contract || m.principalDuty != ref.duty then throw .scope
  if f.completeThrough.before cut then throw (.damages .incomplete)
  if c.substituteHeads.any (fun id => !f.heads.any (·.id == id)) then throw .scope
  let instead ← c.wantsMoney cut asOf
  if instead then
    let some applies := c.applicable.atTime asOf | throw (.proof ref.duty)
    if !applies then throw .scope
  let done := match m.performance.obligation.history with
    | .pending => false | .fulfilled event => event.day ≤ cut.day
  let previous := f.receipts.filter (fun row => row.ref == ref && !cut.before row.when &&
    row.credit == .paidDamages && row.amount > 0 && c.substitutePayments.contains row.id)
  let award := fun (file : File Key Party) =>
    (PenaltyRecovery.award file m.breach m.sanction m.lossRule
      (m.lossChoices.getD ⟨f.completeThrough,[]⟩) cut asOf pay).mapError Issue.damages
  let withValue : Except (Issue Key) Bool :=
    if done then .ok false
    else if instead then .ok true
    else if c.substituteHeads.isEmpty && previous.isEmpty then .ok false
    else ((m.byCompensation cut asOf).map Option.isSome).mapError Issue.prior
  -- После полного возмещения учитываем вместе стоимость и погасивший её платёж.
  -- Подтверждённая передача исключает стоимость и при споре о компенсации.
  if withValue.toOption != some false then
    if (← r.conveyance ref c.right c.arose cut asOf true) != some .alreadyDelivered then
      if ← withValue then return ← award f
  if !previous.isEmpty then throw (.damages .incompatibleCredit)
  let independent := {f with
    heads := f.heads.filter (fun h => !c.substituteHeads.contains h.id)
    creditorConduct := f.creditorConduct.filter (fun review => match review.target with
      | .head id => review.ref != ref || !c.substituteHeads.contains id | _ => true)
    prior404 := f.prior404.filter (fun entry => !c.substituteHeads.contains entry.1)
    receipts := f.receipts.filter (fun p => match p.credit with
      | .restored id => !c.substituteHeads.contains id | _ => true)}
  award independent

end Obligations.Damages.IndividualDelivery
