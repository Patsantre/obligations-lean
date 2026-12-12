import Obligations.CessionAdmission
import Obligations.TransferredRights
import Obligations.Sale

/-! Сарбаш, гл. 4, § 8, с. 228–230. Соглашение охватывает определимое
требование. Момент возникновения, приобретение цедентом и срок исполнения
исходного обязательства имеют разные последствия. -/
namespace Obligations.ClaimTransfer.Future
open Surety (Moment)
variable {Key Party Item Act : Type}

inductive Problem where
  | incompleteHistory | chronology | conflictingRights | identityEvidence | conflictingDesignation
  | specialLaw | differentSource | acquisition | account (why : Issue) | admission (why : Admission.Problem)
  deriving DecidableEq

/-- Конкретное право, установленное по исходному обязательству. available —
момент его возникновения у цедента или состоявшегося приобретения цедентом.
quantity — сумма именно в этот момент, до последующих проводок. -/
structure Right (Key Party Item : Type) where
  claim : Claim Key Party Item
  contract : Key
  category : Key
  arose : Moment
  available : Moment
  exercise : ExerciseTerms
  /-- При производном приобретении указывается предшествующая уступка. -/
  acquiredUnder : Option Key := none

/-- previouslyApplied — ранее полученный аванс в сумме, уже зачтённой в цену до первой проводки этой выписки. -/
def Right.salePrice (sale : Sale Party Key) (contract right : Key) (money : Item)
    (arose : Moment) (exercise : ExerciseTerms) (previouslyApplied := 0) : Right Key Party Item :=
  {claim := ⟨right,sale.payment.debtor,sale.payment.creditor,money,sale.priceRubles-previouslyApplied,true,.ordinary⟩,
   contract,category := sale.item,arose,available := arose,exercise}

def Right.matchesOpening [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (r : Right Key Party Item)
    (f : File Key Party Item) :=
  f.claim.id == r.claim.id && f.claim.debtor == r.claim.debtor && f.claim.creditor == r.claim.creditor &&
    f.claim.item == r.claim.item && f.claim.monetary == r.claim.monetary && f.claim.character == r.claim.character &&
    !f.opening.before r.available && f.claim.quantity ≤ r.claim.quantity &&
    (!f.opensBeforeEntries || f.opening != r.available || f.claim.quantity == r.claim.quantity)

/-- На момент приобретения берётся действительный перешедший остаток
предыдущей выписки, включая частичное погашение до перехода. Если выписку
открыли позднее возникновения права, в ней уже учтены предыдущие платежи. -/
def Right.acquired [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (r : Right Key Party Item)
    (f : File Key Party Item) : Except Problem (Right Key Party Item) := do
  if !r.matchesOpening f then throw .differentSource
  let s ← f.onTransfer |>.mapError Problem.account
  if !s.finding.passes then throw .acquisition
  return {r with claim := {r.claim with creditor := s.holder,quantity := s.holderBalance},
                 available := f.proposal.move.effective,acquiredUnder := some f.proposal.id}

inductive Kind where | existing | futureAtOrigin | futureAcquisition deriving DecidableEq

def Right.kind (r : Right Key Party Item) (agreement : Moment) :=
  if !agreement.before r.available then Kind.existing
  else if r.acquiredUnder.isSome then .futureAcquisition else .futureAtOrigin

/-- Все подходящие права либо одно, определяемое согласованным способом.
Для записи в реестре указывается именно согласованная позиция. -/
inductive Selection (Key : Type) where
  | each | named (right : Key) | register (slot : Key) | unspecifiedOne
  deriving DecidableEq

structure Description (Key Party Item : Type) where
  selection : Selection Key
  contract : Option Key := none
  category : Option Key := none
  debtors : Option (List Party) := none
  item : Option Item := none
  /-- Обе границы относятся к возникновению самого права и включаются. -/
  fromTime : Option Moment := none
  untilTime : Option Moment := none

def Description.covers [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (d : Description Key Party Item) (r : Right Key Party Item) :=
  !d.contract.any (· != r.contract) && !d.category.any (· != r.category) &&
  !d.debtors.any (fun parties => !parties.contains r.claim.debtor) && !d.item.any (· != r.claim.item) &&
  !d.fromTime.any r.arose.before && !d.untilTime.any (·.before r.arose)

structure Designation (Key : Type) where
  deal : Key
  slot : Key
  right : Key
  fixedOn : Moment
  /-- Когда документ об уже состоявшемся определении представлен для оценки. -/
  knownOn : Moment
  deriving DecidableEq

inductive Clock (Key : Type) where
  | onAvailability | notBefore (stamp : Moment) | onEvent (condition : Key) | awaitingCondition
  deriving DecidableEq

structure Trigger (Key : Type) where
  deal : Key
  condition : Key
  /-- none обозначает единое событие для всей совокупности требований. -/
  right : Option Key
  time : Moment
  deriving DecidableEq

structure Deal (Key Party Item : Type) where
  id : Key
  assignor : Party
  assignee : Party
  /-- Дата заключения установленного соглашения. -/
  agreed : Moment
  description : Description Key Party Item
  clock : Clock Key := .onAvailability
  /-- Содержит специальный закон и установленное им правило. Если само
  правило пока не установлено, обычный момент перехода не подставляется. -/
  statute : Option (Key × Option (Clock Key)) := none

def later (a b : Moment) := if a.before b then b else a

theorem laterBounds (a b : Moment) : (later a b).before a = false ∧ (later a b).before b = false := by
  unfold later
  split <;> rename_i h <;> simp [Moment.before] at * <;> omega

structure Register (Key : Type) where
  completeThrough : Moment
  designations : List (Designation Key) := []
  triggers : List (Trigger Key) := []

def Register.identifies [DecidableEq Key] (reg : Register Key) (deal right : Key)
    (how : Selection Key) (effective asOf : Moment) : Except Problem Bool := do
  match how with
  | .each => return true
  | .named id => return right == id
  | .unspecifiedOne => throw .identityEvidence
  | .register slot =>
    let entries := reg.designations.filter (fun e => e.deal == deal && e.slot == slot && !effective.before e.fixedOn)
    if entries.any (fun e => e.knownOn.before e.fixedOn) then throw .chronology
    let visible := entries.filter (fun e => !asOf.before e.knownOn)
    match (visible.map Designation.right).eraseDups with
    | [] => throw .identityEvidence
    | [key] => return right == key
    | _ => throw .conflictingDesignation

/-- Первое установленное наступление названного события. Записи для другого
требования или другого договора финансирования не меняют дату перехода. -/
private def Clock.release [DecidableEq Key] (clock : Clock Key) (deal right : Key) (agreed cut : Moment)
    (reg : Register Key) : Option Moment := Id.run do
  match clock with
  | .awaitingCondition => return none
  | .onAvailability => return some agreed
  | .notBefore stamp => return some stamp
  | .onEvent condition =>
    let mut first : Option Moment := none
    for e in reg.triggers do
      if e.deal == deal && e.condition == condition && !e.right.any (· != right) &&
          !e.time.before agreed && !cut.before e.time && !first.any (fun old => !e.time.before old) then
        first := some e.time
    return first

private def Deal.clockRule (d : Deal Key Party Item) : Except Problem (Clock Key) :=
  match d.statute with
  | none => .ok d.clock
  | some (_,some rule) => .ok rule
  | some (_,none) => .error .specialLaw

/-- Срок распоряжения по договору и закону, ещё до проверки наличия права у цедента. -/
def Deal.releaseOn [DecidableEq Key] (d : Deal Key Party Item) (right : Key) (reg : Register Key)
    (cut : Moment) : Except Problem (Option Moment) := do
  let clock ← d.clockRule
  return (clock.release d.id right d.agreed cut reg).map (later d.agreed)

def Deal.scheduled [DecidableEq Key] (d : Deal Key Party Item) (r : Right Key Party Item)
    (reg : Register Key) (cut : Moment) : Except Problem (Option Moment) := do
  return (← d.releaseOn r.claim.id reg cut).map (later r.available)

theorem Deal.scheduledByDate [DecidableEq Key] (d : Deal Key Party Item) (r : Right Key Party Item)
    (reg : Register Key) (cut : Moment) (deadline : Option Moment) (ordinary : d.statute = none)
    (rule : d.clock = (match deadline with | none => .onAvailability | some t => .notBefore t)) :
    d.scheduled r reg cut = .ok (some (later r.available (later d.agreed (deadline.getD d.agreed)))) := by
  cases deadline <;> simp_all [Deal.scheduled,Deal.releaseOn,Deal.clockRule,Clock.release,
    Option.getD,bind,Except.bind,pure,Except.pure,Option.map,Id.run]

theorem scheduledAfterAcquisition [DecidableEq Key] (d : Deal Key Party Item) (r : Right Key Party Item)
    (reg : Register Key) (cut stamp : Moment) (result : d.scheduled r reg cut = .ok (some stamp)) :
    stamp.before r.available = false := by
  cases h : d.clockRule with
  | error e => simp [Deal.scheduled,Deal.releaseOn,h,bind,Except.bind] at result
  | ok rule =>
    cases h' : rule.release d.id r.claim.id d.agreed cut reg with
    | none => simp [Deal.scheduled,Deal.releaseOn,h,h',bind,Except.bind,pure,Except.pure] at result
    | some required =>
      simp [Deal.scheduled,Deal.releaseOn,h,h',bind,Except.bind,pure,Except.pure] at result
      subst stamp
      exact (laterBounds _ _).1

inductive Stage where
  | notArisen | notAcquired | beforeAgreement | outsideDescription | awaitingTransfer | identified (kind : Kind) (atTime : Moment)
  deriving DecidableEq

def Deal.stage [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (d : Deal Key Party Item)
    (r : Right Key Party Item) (reg : Register Key) (cut asOf : Moment) : Except Problem Stage := do
  if asOf.before cut || r.available.before r.arose then throw .chronology
  if reg.completeThrough.before asOf then throw .incompleteHistory
  if cut.before r.arose then return .notArisen
  if cut.before r.available then return .notAcquired
  if cut.before d.agreed then return .beforeAgreement
  if r.claim.creditor != d.assignor || !d.description.covers r then return .outsideDescription
  if let .named key := d.description.selection then
    if key != r.claim.id then return .outsideDescription
  let some effective ← d.scheduled r reg cut | return .awaitingTransfer
  if cut.before effective then return .awaitingTransfer
  if !(← reg.identifies d.id r.claim.id d.description.selection effective asOf) then return .outsideDescription
  return .identified (r.kind d.agreed) effective

/-- Для различения состава имущества непосредственно при переходе.
Обе записи могут иметь одну календарную отметку. -/
structure TitleStep (Party : Type) where
  holder : Party
  time : Moment
  units : Nat
  deriving DecidableEq

structure History (Key Party Item : Type) where
  register : Register Key
  payments : List (Entry Key (Posting Key Party Item)) := []
  notices : List (Notice Key Party) := []
  proofs : List (TransferProof Key Party) := []

/-- Условия именно этого права. Включают согласия по § 7, объём по § 3
и обстоятельства договорного ограничения. -/
structure Restrictions (Key Party : Type) extends Admission.Conditions Key Party where
  terms : Terms := {}
  scope : Scope := {}
  knewOrShouldKnow : Bool := false
  jointIntentToHarm : Bool := false
  annulledOnDebtorSuit : Bool := false
  destination : DestinationChange := .ordinary

structure Snapshot (Key Party Item : Type) where
  stage : Stage
  /-- Вне времени принадлежности цеденту или цессионарию выписка отсутствует. -/
  file : Option (File Key Party Item)

private def Deal.proposal (d : Deal Key Party Item) (r : Right Key Party Item) (s : Stage)
    (limits : Restrictions Key Party) : Proposal Key Party :=
  let (effective,active) := match s with | .identified _ atTime => (atTime,true) | _ => (r.available,false)
  {id := d.id,move := ⟨r.claim.id,r.claim.debtor,r.claim.creditor,d.assignee,effective⟩,
   route := .agreement active active,knewOrShouldKnow := limits.knewOrShouldKnow,
   jointIntentToHarm := limits.jointIntentToHarm,annulledOnDebtorSuit := limits.annulledOnDebtorSuit,
   destination := limits.destination}

private def Right.ledger (r : Right Key Party Item) (h : History Key Party Item) (p : Proposal Key Party)
    (limits : Restrictions Key Party) : File Key Party Item :=
  {claim := r.claim,opening := r.available,opensBeforeEntries := true,completeThrough := h.register.completeThrough,
   proposal := p,terms := limits.terms,scope := limits.scope,payments := h.payments,notices := h.notices,proofs := h.proofs}

/-- Выписка исходного кредитора, пока соглашение сторон ещё не заключено. -/
def Right.beforeAgreement (r : Right Key Party Item) (h : History Key Party Item)
    (deal : Key) (recipient : Party) (cut asOf : Moment) : Except Problem (Snapshot Key Party Item) := do
  if asOf.before cut || r.available.before r.arose then throw .chronology
  if h.register.completeThrough.before asOf then throw .incompleteHistory
  if cut.before r.arose then return ⟨.notArisen,none⟩
  if cut.before r.available then return ⟨.notAcquired,none⟩
  if r.acquiredUnder.isSome || r.available != r.arose then throw .differentSource
  let p : Proposal Key Party := {id := deal,move := ⟨r.claim.id,r.claim.debtor,r.claim.creditor,recipient,r.available⟩,
                                  route := .agreement false false}
  let file := r.ledger h p {}
  return ⟨.beforeAgreement,some {file with completeThrough := cut}⟩

private def Deal.document [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (d : Deal Key Party Item)
    (r : Right Key Party Item) (h : History Key Party Item) (s : Stage) (cut asOf : Moment)
    (limits : Restrictions Key Party) : Except Problem (File Key Party Item) := do
  let ledger := r.ledger h (d.proposal r s limits) limits
  let c : Admission.Case Key Party Item := {toConditions := limits.toConditions,ledger}
  (c.fileThrough cut asOf).mapError Problem.admission

/-- Отчёт по праву, возникшему у цедента. Для приобретённого у другого
кредитора права нужна его исходная выписка и вся цепочка уведомлений. -/
def Deal.atTime [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (d : Deal Key Party Item)
    (r : Right Key Party Item) (h : History Key Party Item) (cut asOf : Moment)
    (limits : Restrictions Key Party := {}) : Except Problem (Snapshot Key Party Item) := do
  let s ← d.stage r h.register cut asOf
  if s = .notArisen || s = .notAcquired then return ⟨s,none⟩
  if r.acquiredUnder.isSome || r.arose != r.available then throw .differentSource
  return ⟨s,some (← d.document r h s cut asOf limits)⟩

def Snapshot.provenance [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (s : Snapshot Key Party Item) :
    Except Problem (List (TitleStep Party)) := do
  let some f := s.file | return []
  let origin := TitleStep.mk f.claim.creditor f.opening f.claim.quantity
  let .identified _ stamp := s.stage | return [origin]
  let transition ← f.onTransfer |>.mapError Problem.account
  return if transition.finding.passes then [origin,⟨transition.holder,stamp,transition.holderBalance+transition.byIdentity⟩] else [origin]

theorem noClaimBeforeOrigin [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (d : Deal Key Party Item) (r : Right Key Party Item) (h : History Key Party Item)
    (cut asOf : Moment) (limits : Restrictions Key Party)
    (ordered : asOf.before cut = false) (valid : r.available.before r.arose = false)
    (complete : h.register.completeThrough.before asOf = false) (early : cut.before r.arose = true) :
    (d.atTime r h cut asOf limits).map (fun s => (s.stage,s.file.isNone)) = .ok (.notArisen,true) := by
  simp [Deal.atTime,Deal.stage,ordered,valid,complete,early,bind,Except.bind,Except.map,pure,Except.pure]

structure Holding (Key Party Item : Type) where
  right : Key
  debtor : Party
  item : Item
  atTime : Moment
  acquired : Nat
  remaining : Nat
  deriving DecidableEq

/-- Выписка по каждой возникшей у цедента продаже. Валюта, покупатель
и идентификатор сохраняются, поэтому зачёт не переносится на другой долг. -/
def Deal.portfolio [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (d : Deal Key Party Item)
    (rights : List (Right Key Party Item)) (h : History Key Party Item) (cut asOf : Moment)
    (limits : Key → Restrictions Key Party := fun _ => {}) : Except Problem (List (Holding Key Party Item)) := do
  if asOf.before cut then throw .chronology
  if h.register.completeThrough.before asOf then throw .incompleteHistory
  let mut seen := []
  let mut holdings := []
  for r in rights do
    if cut.before r.arose then continue
    if seen.contains r.claim.id then throw .conflictingRights
    seen := r.claim.id :: seen
    if let .identified _ effective := (← d.stage r h.register cut asOf) then
      if r.acquiredUnder.isSome || r.available != r.arose then throw .differentSource
      let f ← d.document r h (.identified (r.kind d.agreed) effective) cut asOf (limits r.claim.id)
      let atMove ← f.onTransfer |>.mapError Problem.account
      if atMove.finding.passes then
        let now ← f.atTime cut |>.mapError Problem.account
        holdings := ⟨r.claim.id,r.claim.debtor,r.claim.item,effective,atMove.holderBalance+atMove.byIdentity,now.holderBalance⟩ :: holdings
  return holdings.reverse

/-- Требование приобретено у другого кредитора. История первого перехода
с его платежами и уведомлениями сохраняется для должника. Здесь далее
уступается весь приобретённый остаток (он мог быть частью исходного долга). -/
def Deal.afterPurchase [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (d : Deal Key Party Item)
    (original : Right Key Party Item) (upstream : File Key Party Item) (reg : Register Key)
    (cut asOf : Moment) (limits : Restrictions Key Party := {}) :
    Except Problem (Stage × Series Key Party Item) := do
  if asOf.before cut || upstream.proposal.move.effective.before original.arose then throw .chronology
  if upstream.completeThrough.before cut || reg.completeThrough.before asOf then throw .incompleteHistory
  if !original.matchesOpening upstream then throw .differentSource
  let chain : Series Key Party Item := {base := {upstream with completeThrough := cut}}
  if cut.before original.arose then return (.notArisen,chain)
  if cut.before upstream.proposal.move.effective then return (.notAcquired,chain)
  let purchase ← upstream.onTransfer |>.mapError Problem.account
  if !purchase.finding.passes then return (.notAcquired,chain)
  let r ← original.acquired upstream
  let stage ← d.stage r reg cut asOf
  let .identified _ stamp := stage | return (stage,chain)
  -- Для последующей уступки важен остаток перед проводками с той же отметкой.
  let prior := {upstream with payments := upstream.payments.filter (fun e => e.time.before stamp)}
  let balance := (← prior.atTime stamp |>.mapError Problem.account).holderBalance
  if (← limits.scope.principal.resolve balance |>.mapError Problem.account) != balance then throw (.account .partialTitle)
  let atMove := {r with claim := {r.claim with quantity := balance}}
  let downstream ← d.document atMove {register := reg} stage cut asOf limits
  let links := if stamp == upstream.proposal.move.effective then [(upstream.proposal.id,d.id)] else []
  return (stage,{chain with subsequent := [⟨downstream.proposal,some downstream.terms⟩],immediateLinks := links})

end Obligations.ClaimTransfer.Future
