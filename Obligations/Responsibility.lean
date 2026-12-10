import Obligations.DamageSources

/-! Сарбаш, гл. 5, § 10, с. 286–291. Квалификация конкретного нарушения
на дату исследования доказательств. Факты относятся к указанному должнику,
обязанности и времени нарушения, включая причинную связь. -/
namespace Obligations.Responsibility
open Damages
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {Key Party Item Act : Type}

inductive Grade where | ordinaryNegligence | grossNegligence | intentional
  deriving DecidableEq

/-- Эти два вывода суд делает по характеру обязанности и условиям оборота.
Оценка всех мер не подменяется подсчётом представленных документов. -/
structure Care where
  requiredDiligence : Evidence := .pending
  allProperMeasures : Evidence := .pending

private def jointly (items : List (Option Bool)) : Option Bool :=
  if items.contains (some false) then some false
  else if items.all (· == some true) then some true else none

def Care.result (c : Care) (asOf : Moment) :=
  jointly [c.requiredDiligence.atTime asOf,c.allProperMeasures.atTime asOf]

inductive Cause where | externalEvent | supplierDefault | marketShortage | noFunds
  deriving DecidableEq

structure Hindrance (Key : Type) where
  id : Key
  cause : Cause
  starts : Moment
  /-- Момент, с которого надлежащее исполнение снова возможно. -/
  ends : Option Moment
  extraordinary : Evidence
  unavoidableForPeers : Evidence
  beyondControl : Evidence
  madePerformanceImpossible : Evidence
  deriving DecidableEq

def Hindrance.qualifies (h : Hindrance Key) (atTime asOf : Moment) : Option Bool :=
  if h.cause != .externalEvent || atTime.before h.starts || h.ends.any (fun t => !atTime.before t) then some false
  else jointly [h.extraordinary.atTime asOf,h.unavoidableForPeers.atTime asOf,
    h.beyondControl.atTime asOf,h.madePerformanceImpossible.atTime asOf]

inductive Standard where | fault | businessRisk | grossOrIntent
  deriving DecidableEq

inductive Basis (Key : Type) where
  | general
  /-- Правовая квалификация специальной нормы установлена для данного эпизода. -/
  | statute (provision : Key) (rule : Standard)
  | agreement (clause : Key) (agreed : Moment) (otherwiseValid : Evidence) (rule : Standard)

/-- Часть 2 ст. 901 применяется к утрате, недостаче или повреждению
принятых на хранение вещей после наступления обязанности их забрать. -/
def storageBasis (provision : Key) (collectionDue loss : Moment) (coveredLoss : Bool)
    (otherwise : Basis Key) : Basis Key :=
  if coveredLoss && !loss.before collectionDue then .statute provision .grossOrIntent else otherwise

structure Facts (Key : Type) where
  wrongful : Evidence
  inBusiness : Evidence
  care : Care := {}
  /-- Установленная степень вины именно в оцениваемом нарушении. -/
  grade : Option (Moment × Grade) := none
  /-- Самостоятельная оценка доказательств отсутствия умысла (п. 7 Пленума № 7). -/
  noIntent : Evidence := .pending
  obstacles : List (Hindrance Key) := []
  basis : Basis Key := .general

structure Case (Key Party : Type) where
  ref : Ref Key Party
  factsAt : Moment → Facts Key
  /-- Окончание исследования доказательств по этому эпизоду. При новом
  рассмотрении дела используется дата и комплект доказательств нового рассмотрения. -/
  closed : Option Moment := none

inductive Result where
  | lawful | noFault | forceMajeure | belowThreshold
  | culpable | faultNotRebutted | businessRisk | liableUnderEitherRule
  | pending | conflicting
  deriving DecidableEq

def Result.liability : Result → Penalty.Liability
  | .lawful | .noFault | .forceMajeure | .belowThreshold => .excused
  | .culpable | .faultNotRebutted | .businessRisk | .liableUnderEitherRule => .liable
  | .pending | .conflicting => .unknown

private def Facts.knownGrade (f : Facts Key) (known : Moment) :=
  (f.grade.filter (fun g => !known.before g.1)).map Prod.snd

private def Case.closedBy (c : Case Key Party) (atTime asOf : Moment) :=
  c.closed.filter (fun t => !t.before atTime && !asOf.before t)

inductive Intent where | present | absent | notRebutted | openRecord | conflict
  deriving DecidableEq

private def Facts.intent (f : Facts Key) (known : Moment) (closed : Bool) : Intent := Id.run do
  let g := f.knownGrade known
  let positive := g == some .intentional || f.noIntent.atTime known == some false
  let negative := f.noIntent.atTime known == some true || f.care.result known == some true ||
    g == some .ordinaryNegligence || g == some .grossNegligence
  if positive && negative then return .conflict
  if positive then return .present
  if negative then return .absent
  return if closed then .notRebutted else .openRecord

private def Facts.under [DecidableEq Key] (f : Facts Key) (rule : Standard) (atTime known : Moment)
    (closed : Bool) : Result := Id.run do
  if f.obstacles.any (fun h => h.ends.any (·.before h.starts) ||
      f.obstacles.any (fun other => other.id == h.id && other != h)) then return .conflicting
  let grade := f.knownGrade known
  let care := f.care.result known
  let intent := f.intent known closed
  let force := f.obstacles.any (fun h => h.qualifies atTime known == some true)
  if intent == .conflict || (grade.isSome && care == some true) ||
      (force && (grade.isSome || intent == .present)) then return .conflicting
  if force then return .forceMajeure
  if intent == .present then return .culpable
  match rule with
  | .fault =>
    if care == some true then return .noFault
    if grade.isSome || care == some false then return .culpable
    return if closed then .faultNotRebutted else .pending
  | .grossOrIntent =>
    if grade == some .grossNegligence then return .culpable
    if grade == some .ordinaryNegligence || care == some true then return .belowThreshold
    return .pending
  | .businessRisk =>
    if grade.isSome then return .culpable
    return if closed then .businessRisk else .pending

private def Facts.general [DecidableEq Key] (f : Facts Key) (atTime known : Moment) (closed : Bool) : Result :=
  match f.inBusiness.atTime known with
  | some b => f.under (if b then .businessRisk else .fault) atTime known closed
  | none =>
    let ordinary := f.under .fault atTime known closed
    let business := f.under .businessRisk atTime known closed
    if ordinary == business then ordinary
    else if ordinary.liability == .liable && business.liability == .liable then .liableUnderEitherRule
    else .pending

def Case.decide [DecidableEq Key] (c : Case Key Party) (atTime asOf : Moment) : Result := Id.run do
  if atTime.before c.ref.occurred || asOf.before atTime then return .pending
  let f := c.factsAt atTime
  let closed := c.closedBy atTime asOf
  let known := closed.getD asOf
  match f.wrongful.atTime known with
  | some false => return .lawful
  | none => return .pending
  | some true =>
    match f.basis with
    | .general => return f.general atTime known closed.isSome
    | .statute _ rule => return f.under rule atTime known closed.isSome
    | .agreement _ agreed valid rule =>
      let ordinary := f.general atTime known closed.isSome
      if atTime.before agreed || valid.atTime known == some false then return ordinary
      let chosen := f.under rule atTime known closed.isSome
      if chosen == ordinary then return ordinary
      if valid.atTime known == none then return .pending
      if agreed.before atTime && chosen.liability == .excused && ordinary.liability != .excused then
        match f.intent known closed.isSome with
        | .absent => return chosen
        | .present | .notRebutted => return ordinary
        | .conflict => return .conflicting
        | .openRecord => return .pending
      return chosen

/-- Оговорка и сумма убытков используют один комплект доказательств умысла. -/
def Case.fileAt [DecidableEq Key] [DecidableEq Party] (c : Case Key Party) (f : File Key Party)
    (asOf : Moment) : Except (Issue Key) (File Key Party) := do
  if c.ref != f.ref || f.limitTerms.any (fun x => x.ref != c.ref) then throw .scope
  let stamp := c.ref.occurred
  let closed := c.closedBy stamp asOf
  let known := closed.getD asOf
  let intent := (c.factsAt stamp).intent known closed.isSome
  let evidence : Evidence := match intent with
    | .present => .decided true known | .absent => .decided false known | _ => .pending
  let terms := f.limitTerms.map fun t => {t with clause := t.clause.map fun x =>
    {x with intentionalBreach := evidence, intentRecordClosed := if intent == .conflict then none else closed}}
  let limit := match f.limit with
    | .inAdvance cap _ => if intent == .notRebutted then Limit.full else .inAdvance cap evidence
    | other => other
  return {f with limit,limitTerms := terms}

/-- Разовый установленный эпизод. Причинная связь каждой статьи убытков
с этим эпизодом по-прежнему проверяется при оценке убытков. -/
def Case.award [DecidableEq Key] [DecidableEq Party] (c : Case Key Party) (f : File Key Party)
    (occurred : Option (Ref Key Party)) (cut asOf : Moment) (pay : Key → Nat → Act) := do
  let file ← c.fileAt f asOf
  let breach := occurred.map (fun r => Breach.mk r (c.decide r.occurred asOf).liability)
  file.award breach cut asOf pay

/-- Просрочка и должник определяются по существующей истории подряда. -/
def Case.workAward [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (c : Case Key Party) (contract : ContractTransfer.Case Key Party Item) (f : File Key Party)
    (cut asOf : Moment) (pay : Key → Nat → Act) := do
  let file ← (c.fileAt f asOf).mapError SourceIssue.damages
  Damages.workAward contract file cut asOf (fun r =>
    if c.ref == r then (c.decide r.occurred asOf).liability else .unknown) pay

/-- Факт просрочки и дневная база берутся из исходного обязательства. При
перерыве сила обстоятельства проверяется заново для каждого дня начисления.
withinDay задаёт момент длящегося нарушения внутри дня. В первый день
оценка начинается не раньше самого нарушения. -/
def Case.incident [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (sourceRef : Ref Key Party) (i : Penalty.Incident Key Party) (asOf : Moment) (withinDay := 0) :
    Except (Issue Key) (Penalty.Incident Key Party) := do
  if sourceRef != c.ref || i.debtId != c.ref.duty || i.debtor != c.ref.debtor || i.creditor != c.ref.creditor then
    throw .scope
  return {i with responsibleOn := fun day =>
    let hour := if day == c.ref.occurred.day then max withinDay c.ref.occurred.withinDay else withinDay
    (c.decide ⟨day,hour⟩ asOf).liability}

theorem businessCareAlone (c : Care) (t : Moment) (diligent : c.result t = some true) :
    (Facts.mk (Key := Unit) .pending .pending c none .pending [] .general).under .businessRisk t t true =
      .businessRisk := by
  simp [Facts.under,Facts.intent,Facts.knownGrade,diligent,Evidence.atTime]
  rfl

end Obligations.Responsibility
