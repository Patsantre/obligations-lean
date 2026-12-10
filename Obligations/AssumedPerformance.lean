import Obligations.DebtAssumption
import Obligations.Surety

namespace Obligations.DebtAssumption
open Surety (Moment)
open ClaimTransfer (Entry)
variable {Key Party Item Act : Type}

structure Opening (Key Party Item : Type) where
  contract : Key
  claim : ClaimTransfer.Claim Key Party Item
  exercise : ClaimTransfer.ExerciseTerms
  time : Moment
  /-- Остаток на начало указанного момента. Для среза из действующей выписки ставится false. -/
  includeOpening : Bool := true

def Opening.ofRight (r : ClaimTransfer.Future.Right Key Party Item) : Opening Key Party Item :=
  ⟨r.contract,r.claim,r.exercise,r.available,true⟩

inductive Capacity (Key Party : Type) where
  | principal
  /-- Третье лицо действительно исполнило за указанное обязанное лицо. -/
  | third (forParty : Party)
  /-- Уже зачтённый платёж третьего лица по его отдельному поручительству. -/
  | priorSurety (agreement : Key) (forParty : Party)
  | surety (agreement : Key)
  /-- Уже зачтённая часть исходной выписки, без квалификации нового лица как исполнившего по ст. 391. -/
  | carried
  /-- Денежные средства должника досланы прежним кредитором, указанным как отправитель. -/
  | forwarded
  deriving DecidableEq

structure Receipt (Key Party Item : Type) where
  payer : Party
  recipient : Party
  item : Item
  units : Nat
  capacity : Capacity Key Party := .principal
  deriving DecidableEq

inductive Head where | subrogation | compensation deriving DecidableEq
inductive Posting (Key Party Item : Type) where
  | external (receipt : Receipt Key Party Item)
  /-- Уже принятая и отнесённая к данному процентному периоду часть платежа. -/
  | interestPaid (period : Key) (payer recipient : Party) (item : Item) (units : Nat)
  | internalPayment (head : Head) (payer recipient : Party) (item : Item) (units : Nat)
  deriving DecidableEq

structure Source (Key Party Item : Type) extends Opening Key Party Item where
  through : Moment
  carried : List (Entry Key (Posting Key Party Item)) := []

/-- Продолжение выписки по доле цессионария. Уже прошедшие операции сидят в
начальном остатке; позднейшие проводки переносятся с прежними ключами только
в сумме фактического погашения этой доли. Пересылка зачтённого даёт нуль. -/
def Source.fromAssignee [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (b : ClaimTransfer.Bargain.Book Key Party Item) (id : Key) (opening through asOf : Moment) :
    Except Problem (Source Key Party Item) := do
  if through.before opening || asOf.before through then throw .chronology
  let some r := b.rights.find? (fun x => x.claim.id == id) | throw .wrongDebt
  let initial ← (b.rightAt id opening asOf).mapError Problem.source
  let holder := b.contract.assignee
  if initial.holder != some holder || !initial.finding.any ClaimTransfer.Finding.passes then throw .custody
  let claim := {r.claim with creditor := holder,quantity := initial.assigned}
  let prior := (b.upstream id).map (fun file => file.payments) |>.getD []
  let rows ← (ClaimTransfer.rowsThrough id opening through (prior ++ b.history.payments)).mapError Problem.ledger
  let mut previous := initial.assigned
  let mut carried := []
  for row in rows do
    let p ← (b.rightAt id row.time asOf).mapError Problem.source
    if p.holder != some holder || p.assigned > previous then throw .custody
    let credit := previous-p.assigned
    let payer := match row.event with
      | .pay x | .payAllocated x _ | .paidForDebtor x | .protectedAtOther _ x _ => x.payer
      | .forward _ x => x.payer
    -- Нулевая строка тоже резервирует прежний ключ операции.
    let capacity := if row.event matches .forward .. then Capacity.forwarded else .carried
    carried := ⟨id,row.id,row.time,.external ⟨payer,holder,claim.item,credit,capacity⟩⟩ :: carried
    previous := p.assigned
  let closing ← (b.rightAt id through asOf).mapError Problem.source
  if closing.holder != some holder || closing.assigned != previous then throw .custody
  return {contract := r.contract,claim,exercise := r.exercise,time := opening,includeOpening := false,through,carried := carried.reverse}

inductive InternalRule (Item : Type) where
  | excludedByAgreement | excludedByNature
  /-- Встречное предоставление за каждую единицу, фактически погасившую основной долг.
  Числитель и знаменатель зафиксированы сторонами, округление не предполагается. -/
  | compensate (item : Item) (numerator denominator : Nat)
  deriving DecidableEq

structure InternalTerms (Key Party Item : Type) where
  ref : Ref Key Party
  effective : Moment
  provedOn : Moment
  rule : InternalRule Item
  /-- Собственный срок встречного предоставления по внутреннему соглашению. -/
  due : Option ClaimTransfer.ExerciseTerms := none

/-- Суд принял заявление этого ответчика в споре по указанному требованию. -/
structure LimitationPlea (Key Party : Type) where
  debt : Key
  plaintiff : Party
  respondent : Party
  raised : Moment

structure File (Key Party Item : Type) where
  debt : Source Key Party Item
  agreement : Agreement Key Party
  facts : Facts Key Party
  journal : List (Entry Key (Posting Key Party Item)) := []
  internalTerms : Option (InternalTerms Key Party Item) := none
  pleas : List (LimitationPlea Key Party) := []
  /-- Назначение перенесённой операции, когда плательщик сам вступил в долг
  или стал поручителем. Ключ — в общей выписке по одному исходному долгу. -/
  carriedCapacity : Key → Option (Capacity Key Party) := fun _ => none

structure Contribution where
  time : Moment
  units : Nat
  mode : Mode
  deriving DecidableEq

structure ThirdSuretyPayment (Key Party : Type) where
  payer : Party
  forParty : Party
  time : Moment
  receipt : Surety.Receipt Key

structure Running (Key Party : Type) (face : Nat) where
  /-- Даже при двух обязанных лицах у кредитора один внешний баланс. -/
  account : PluralObligation.Account (.solidaryDebtors (n := 2) (face := face))
  credited : List (Moment × Nat) := []
  incomingPayments : List Contribution := []
  suretyPayments : List (Surety.Receipt Key) := []
  thirdSuretyPayments : List (ThirdSuretyPayment Key Party) := []
  carriedWithoutCapacity : List Party := []
  unclassified : List Key := []
  thirdPartyApplied : Nat := 0
  excess : Nat := 0

def Mode.owesOriginal (m : Mode) := m != .replacement
def Mode.owesIncoming (m : Mode) := m != .originalOnly

private def File.check [DecidableEq Key] [DecidableEq Party] (f : File Key Party Item) (cut asOf : Moment) : Except Problem Unit := do
  let r := f.agreement.ref
  let source := f.debt
  if source.contract != r.contract || source.claim.id != r.debt || source.claim.debtor != r.original ||
      source.claim.creditor != r.creditor then throw .wrongDebt
  if cut.before source.time || asOf.before cut then throw .chronology
  if source.through.before cut || f.facts.completeThrough.before asOf then throw .incomplete
  let initial ← f.agreement.decide f.facts source.time asOf
  if initial.effective.any (fun t => t.before source.time || (t == source.time && !source.includeOpening)) then throw .chronology

def File.rows [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item) (cut : Moment) :=
  (ClaimTransfer.rowsThrough f.debt.claim.id f.debt.time cut (f.debt.carried ++ f.journal) f.debt.includeOpening).mapError Problem.ledger

private def Source.post [DecidableEq Party] [DecidableEq Item] [DecidableEq Key] (source : Source Key Party Item)
    (r : Ref Key Party) (capacityAt : Key → Option (Capacity Key Party)) (s : Running Key Party source.claim.quantity) (decision : Decision) (key : Key) (when : Moment) (x : Receipt Key Party Item) :
    Except Problem (Running Key Party source.claim.quantity) := do
  if x.recipient != r.creditor || x.item != source.claim.item || x.payer == r.creditor then throw .wrongReceipt
  let owes := fun p => (p == r.original && decision.mode.owesOriginal) || (p == r.incoming && decision.mode.owesIncoming)
  let seat : Fin 2 := if x.payer == r.incoming then 1 else 0
  let credit := s.account.creditable seat x.units
  let next := {s with
    account := s.account.post seat x.units
    excess := s.excess+(x.units-credit)
    credited := if credit > 0 then (when,credit) :: s.credited else s.credited}
  let capacity := if x.capacity == .carried then (capacityAt key).getD .carried else x.capacity
  match capacity with
  | .principal =>
    if !owes x.payer then throw .wrongReceipt
    if x.payer != r.incoming || credit == 0 then return next
    return {next with incomingPayments := ⟨when,credit,decision.mode⟩ :: s.incomingPayments}
  | .third forParty =>
    if x.payer == forParty || !owes forParty then throw .wrongReceipt
    return {next with thirdPartyApplied := s.thirdPartyApplied+credit}
  | .priorSurety agreement forParty =>
    if x.payer == forParty || !owes forParty then throw .wrongReceipt
    let receipt := Surety.Receipt.mk r.debt when.day .principal credit (some agreement)
    return {next with
      thirdPartyApplied := s.thirdPartyApplied+credit
      thirdSuretyPayments := ⟨x.payer,forParty,when,receipt⟩ :: s.thirdSuretyPayments}
  | .forwarded => return next
  | .carried =>
    let next := if credit > 0 then {next with carriedWithoutCapacity := x.payer :: s.carriedWithoutCapacity} else next
    if credit > 0 && x.payer == r.incoming && (decision.mode.owesIncoming || decision.finding == .surety) then
      return {next with unclassified := key :: s.unclassified}
    return next
  | .surety key =>
    if decision.finding != .surety || x.payer != r.incoming then throw .wrongReceipt
    return {next with suretyPayments := ⟨r.debt,when.day,.principal,credit,some key⟩ :: s.suretyPayments}

/-- Одна выписка по исходному долгу. Решение о составе должников определяется
по юридическому основанию как на дату среза, так и на дату каждого исполнения. -/
def Source.run [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (source : Source Key Party Item)
    (r : Ref Key Party) (journal : List (Entry Key (Posting Key Party Item)))
    (capacityAt : Key → Option (Capacity Key Party)) (decideAt : Moment → Except Problem Decision)
    (cut : Moment) : Except Problem (Running Key Party source.claim.quantity × Decision) := do
  if source.contract != r.contract || source.claim.id != r.debt || source.claim.creditor != r.creditor ||
      source.claim.debtor != r.original then throw .wrongDebt
  if cut.before source.time then throw .chronology
  if source.through.before cut then throw .incomplete
  let decision ← decideAt cut
  let rows ← (ClaimTransfer.rowsThrough r.debt source.time cut (source.carried ++ journal) source.includeOpening).mapError Problem.ledger
  let mut state : Running Key Party source.claim.quantity := {account := PluralObligation.Account.start _}
  for row in rows do
    if let .external receipt := row.event then
      state ← source.post r capacityAt state (← decideAt row.time) row.id row.time receipt
  return (state,decision)

def File.atTime [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item)
    (cut asOf : Moment) : Except Problem (Running Key Party f.debt.claim.quantity × Decision) := do
  f.check cut asOf
  f.debt.run f.agreement.ref f.journal f.carriedCapacity (fun time => f.agreement.decide f.facts time asOf) cut

theorem oneExternalBalance (s : Running Key Party face) (payer : Fin 2) (units : Nat) :
    (s.account.post payer units).remaining + s.account.creditable payer units = s.account.remaining :=
  s.account.conserved payer units

/-- Доставленное требование ко всему остающемуся основному долгу нового
должника и факты ответа. directlyRecoverable — доступное на дату проверки
погашение зачётом или бесспорным взысканием с основного должника. -/
structure PrimaryDemand (Key Party : Type) where
  ref : Ref Key Party
  byParty : Party
  toParty : Party
  received : Moment
  refused : Option Moment := none
  reasonableTimeEnds : Option Moment := none
  directlyRecoverable : Nat := 0

structure Claims (Party Act : Type) where
  finding : Finding
  mode : Mode
  maturity : ClaimTransfer.Enforceability
  incomingMaturity : ClaimTransfer.Enforceability
  remaining : Nat
  againstOriginal : Option (Obligation Party Act)
  againstIncoming : Option (Obligation Party Act)

/-- Тот же срок давности по исходному долгу. Заявление ответчика действует
в его собственном споре с данным истцом. -/
def File.statusFor [DecidableEq Key] [DecidableEq Party] (f : File Key Party Item)
    (respondent : Party) (cut : Moment) (effective : Option Moment) : ClaimTransfer.Enforceability :=
  let r := f.agreement.ref
  let old := respondent == r.original
  let pleaded := f.pleas.any (fun p => p.debt == r.debt && p.plaintiff == r.creditor &&
    p.respondent == respondent && !cut.before p.raised && (old || effective.any (fun t => !p.raised.before t)))
  let prior := if old then f.debt.exercise.pleadedOn else none
  ({f.debt.exercise with pleadedOn := if pleaded then some cut.day else prior}).onDay cut.day

def File.claims [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item)
    (cut asOf : Moment) (perform : Item → Nat → Act) (demand : Option (PrimaryDemand Key Party) := none)
    (collectible : Option Nat := none) :
    Except Problem (Claims Party Act) := do
  let (s,d) ← f.atTime cut asOf
  let r := f.agreement.ref
  let remaining := s.account.remaining
  let status := f.statusFor r.original cut d.effective
  let incoming := f.statusFor r.incoming cut d.effective
  if status == .evidenceMissing && remaining > 0 then throw .evidence
  let available := collectible.elim remaining (min remaining)
  let due := if status == .enforceable then available else 0
  let mut old := if d.mode.owesOriginal then due else 0
  if d.mode == .subsidiary then
    old := 0
    if let some call := demand then
      if call.ref != r || call.byParty != r.creditor || call.toParty != r.incoming then throw .scope
      if !cut.before call.received && d.effective.any (fun t => !call.received.before t) &&
          ({f.debt.exercise with pleadedOn := none}).onDay call.received.day == .enforceable then
        if call.refused.any (·.before call.received) || call.reasonableTimeEnds.any (·.before call.received) then throw .chronology
        let reply := if call.refused.any (fun t => !cut.before t) then Surety.Reply.refused else
          if call.reasonableTimeEnds.any (·.before cut) then .reasonableTimeExpired else .pending
        old := Surety.Route.subsidiary.available ⟨reply,call.directlyRecoverable,false⟩ due
  let act := perform f.debt.claim.item
  return ⟨d.finding,d.mode,status,incoming,remaining,Money.paymentDuty r.original r.creditor act old,
           Money.paymentDuty r.incoming r.creditor act (if d.mode.owesIncoming && incoming == .enforceable then available else 0)⟩

end Obligations.DebtAssumption
