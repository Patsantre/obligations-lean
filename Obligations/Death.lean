import Obligations.Discharge
import Obligations.StatutoryDebtAccount
import Obligations.MaintenancePayments

/-! Сарбаш, гл. 6, § 12, с. 333–334. Судьба отдельных обязанностей на дату
смерти должника либо кредитора. Личные обязанности и уже созревшие денежные
требования оцениваются отдельно. -/
namespace Obligations.Death
open Discharge
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)
variable {Party Item Act : Type}
abbrev Key (Party : Type) := Target String Party
inductive Side where | debtor | creditor deriving DecidableEq
inductive Status where | original | personallyEnded | passes deriving DecidableEq

structure Event (Party : Type) where
  id : String
  person : Party
  when : Moment
  deathProved : Evidence

structure Bond (Party : Type) where
  key : Key Party
  side : Side
  /-- По установленному содержанию требуются личное участие должника либо
  предоставление лично этому кредитору. -/
  requiresPerson : Evidence
  otherwiseInseparable : Evidence

private def known (id : String) (x : Option Bool) : Except (Damages.Issue String) Bool :=
  x.elim (.error (.factNeeded id)) pure

/-- Первое установленное основание личного характера исполнения. Если оба
основания опровергнуты, общий отрицательный вывод известен с более поздней даты. -/
private def Bond.personalEvidence (b : Bond Party) : Evidence :=
  match b.requiresPerson, b.otherwiseInseparable with
  | .decided true x, .decided true y => .decided true (if x.before y then x else y)
  | .decided true x, _ | _, .decided true x => .decided true x
  | .decided false x, .decided false y => .decided false (if x.before y then y else x)
  | _, _ => .pending

def Event.status [DecidableEq Party] (e : Event Party) (bond : Bond Party) (cut asOf : Moment) :
    Except (Damages.Issue String) Status := do
  if asOf.before cut then throw .chronology
  let who := if bond.side == .debtor then bond.key.debtor else bond.key.creditor
  if who != e.person || cut.before e.when then return .original
  if let .decided true stamp := e.deathProved then
    if stamp.before e.when then throw .chronology
  if !(← known e.id (e.deathProved.atTime asOf)) then return .original
  let personal := bond.personalEvidence.atTime asOf
  return if ← known e.id personal then .personallyEnded else .passes

/-- Запись ст. 418 касается только личного предоставления. На переходящий
денежный долг открывается отдельный расчёт с наследниками. -/
def Event.personalBook [DecidableEq Party] (e : Event Party) (bond : Bond Party)
    (b : Book String Party) (cut asOf : Moment) : Except (Damages.Issue String) (Book String Party) := do
  let book := b.throughDate cut
  match ← e.status bond cut asOf with
  | .original => return book
  | .passes => throw .scope
  | .personallyEnded =>
    let d ← b.findDuty bond.key
    if e.when.before d.case.schedule.opens then throw .chronology
    let row : Record String Party := ⟨bond.key,e.id,e.when,.whole,e.deathProved,
      .event (.code "418") bond.personalEvidence⟩
    if b.records.any (fun x => x.id == row.id && x.target == row.target && x != row) then throw (.conflictingEntry e.id)
    return {book with records := (row :: book.records).eraseDups}

inductive Issue where
  | history (why : Damages.Issue String) | debt (why : StatutoryDebt.Issue)
  | rights (why : ClaimTransfer.Statutory.Problem) | maintenance (why : MaintenancePayments.Issue)
  | scope | opening | recipients | date | evidence
  deriving DecidableEq

/-- Остаток берётся на открытие наследства. Книга содержит события прежних
сторон, последующие операции с наследниками поступают в их адресный журнал. -/
def Event.opening [DecidableEq Party] (e : Event Party) (bond : Bond Party) (side : Side)
    (b : Book String Party) (cut asOf : Moment) : Except Issue Nat := do
  if bond.side != side || (← (e.status bond cut asOf).mapError Issue.history) != .passes then throw .scope
  let h ← (b.history bond.key e.when asOf).mapError Issue.history
  if e.when.before h.schedule.opens then throw .date
  if h.interruptions.any (fun w => w.active e.when .atEvent && w.resumes.isSome) then throw .opening
  let original ← (b.findDuty bond.key).mapError Issue.history
  let laterInBook := fun (tm : Moment) =>
    e.when.before tm && !cut.before tm && !original.case.schedule.completeThrough.before tm
  if original.case.schedule.paid.any (fun q => q.amount > 0 && laterInBook q.when) ||
      original.case.ends.any (fun q => q.ref == h.schedule.ref && laterInBook q.when) ||
      b.records.any (fun q => q.target == bond.key && laterInBook q.when) ||
      b.pacts.any (fun q => laterInBook q.effective && q.legs.any (·.target == bond.key)) then throw .opening
  let atDeath ← (h.position h.whole e.when asOf).mapError Issue.history
  let before ← (h.position h.whole e.when asOf .beforeEvent).mapError Issue.history
  if e.when != h.schedule.opens && atDeath.outstanding != before.outstanding then throw .date
  return atDeath.outstanding

structure Estate (Party Item : Type) where
  identified : Evidence
  heirs : List (StatutoryDebt.HeirFact Party)
  journal : List (ClaimTransfer.Entry String (DebtAssumption.Posting String Party Item)) := []
  otherEstatePayments : List (ClaimTransfer.Entry String (Party × Nat)) := []

/-- Один денежный долг с одной установленной датой срока. Солидарность,
предел стоимости имущества каждого наследника и платежи по другим долгам
того же наследодателя рассчитывает глава 4. -/
def Event.debtorBalance [DecidableEq Party] [DecidableEq Item] (e : Event Party) (bond : Bond Party)
    (b : Book String Party) (estate : Estate Party Item) (unit : Item) (cut asOf : Moment)
    (perform : Item → Nat → Act) : Except Issue (StatutoryDebt.Balance Party Act) := do
  let amount ← e.opening bond .debtor b cut asOf
  let k := bond.key
  let d ← (b.findDuty k).mapError Issue.history
  let [due] := d.case.schedule.due | throw .opening
  if due.amount != d.case.schedule.units || due.when.day == 0 || due.when.withinDay != 0 then throw .opening
  let last := due.when.day-1
  let c : StatutoryDebt.Case String Party Item := {
    ref := ⟨k.contract,k.duty,e.id,k.debtor,k.creditor,e.when⟩,
    debt := {contract := k.contract,claim := ⟨k.duty,k.debtor,k.creditor,unit,amount,true,.ordinary⟩,
             exercise := {maturity := .fixed ⟨last,last,Nat.le_refl _⟩},time := e.when,through := cut},
    ground := .inheritance e.deathProved (finding (some true) asOf) estate.identified estate.heirs,
    establishedThrough := asOf,journal := estate.journal,otherEstatePayments := estate.otherEstatePayments}
  if estate.journal.any (fun x => x.right == k.duty && !e.when.before x.time) then throw .date
  (c.balance cut asOf perform).mapError Issue.debt

/-- Установленные доли самого требования (при разделе). Платежи после
открытия наследства адресуются определённой доле. В том числе проверяется
совпадение приобретателя с должником по ст. 413. -/
def Event.creditorClaims [DecidableEq Party] [DecidableEq Item] (e : Event Party) (bond : Bond Party)
    (b : Book String Party) (unit : Item) (parts : List (ClaimTransfer.Statutory.Entitlement String Party))
    (allocatedAtOpening : Bool) (rows : List (ClaimTransfer.Statutory.AllocatedPayment String Party Item))
    (cut asOf : Moment) (perform : Item → Nat → Act) : Except Issue (List (Obligation Party Act)) := do
  let amount ← e.opening bond .creditor b cut asOf
  if amount == 0 then return []
  let first :: _ := parts | throw .recipients
  let k := bond.key
  let s : ClaimTransfer.Statutory.Succession String Party Item := {
    ledger := {claim := ⟨k.duty,k.debtor,k.creditor,unit,amount,true,.ordinary⟩,
               opening := e.when,opensBeforeEntries := true,completeThrough := cut,
               proposal := {id := e.id,move := ⟨k.duty,k.debtor,k.creditor,first.successor,e.when⟩,route := .byLaw .succession true}},
    event := .inheritance,openingEstablished := e.deathProved,allocatedAtOpening,successors := parts}
  if rows.any (fun x => x.entry.right == k.duty && !e.when.before x.entry.time) then throw .date
  (s.claimsAt cut asOf rows perform).mapError Issue.rights

structure Applicant (Party : Type) where
  person : Party
  cohabitingFamily : Evidence
  dependentUnableToWork : Evidence
  presented : Moment
  /-- Требование направлено обязанному лицу и состоялось к указанной дате. -/
  delivered : Evidence
  deriving DecidableEq

inductive Arrears (Party : Type) where
  | noneDue | claim (person : Party) (amount : Nat) | awaitingApplicants (amount : Nat) | estate (amount : Nat)
  | identityUnresolved (amount : Nat) | extinguishedByIdentity (amount : Nat)
  deriving DecidableEq

/-- Сарбаш, с. 322–323 и 334. Прямого ответа для единственного получателя,
который сам обязан по выплате, в этих параграфах нет. Применение общего
правила совпадения к накопившейся выплате — отдельная реконструкция. -/
def Arrears.forRecipient [DecidableEq Party] (payer who : Party) (amount : Nat)
    (rule : ClaimTransfer.IdentityRule) : Arrears Party :=
  if payer = who then
    match rule with
    | .unresolved => .identityUnresolved amount
    | .ordinary => .extinguishedByIdentity amount
    | .byStatute _ | .byNature _ => .claim who amount
  else .claim who amount

theorem Arrears.ordinary_claim_iff [DecidableEq Party] (payer who recipient : Party)
    (amount claimed : Nat) :
    forRecipient payer who amount .ordinary = .claim recipient claimed ↔
      payer ≠ who ∧ who = recipient ∧ amount = claimed := by
  by_cases h : payer = who <;> simp [forRecipient, h]

/-- Два периода возмещения вреда. На дату смерти уже причитавшиеся суммы
вычисляются по графику главы 2 и банковским зачислениям. В этой модели
смерть последовала в конце дня. Конец четырёх календарных месяцев задаётся
по календарю дела. При нескольких управомоченных нужна разбивка суммы. -/
private def Event.accruedEntitlement [DecidableEq Party] [DecidableEq Bank] (e : Event Party)
    (a : MaintenancePayments.Award Party) (rows : List (MaintenancePayments.Transfer Bank Place))
    (deadline cut asOf : Moment) (applicants : List (Applicant Party)) : Except Issue (Arrears Party) := do
  if asOf.before cut || cut.before e.when || deadline.before e.when || e.person != a.recipient ||
      a.purpose != .injuryToLifeOrHealth then throw .scope
  if let .decided true knownAt := e.deathProved then if knownAt.before e.when then throw .date
  if e.when.withinDay != 24 && (a.first.dueDay == e.when.day || a.second.dueDay == e.when.day ||
      rows.any (fun x => x.wire.performanceDay == some e.when.day)) then throw .date
  if e.deathProved.atTime asOf != some true then throw .evidence
  let ledger ← (a.ledgerThrough rows e.when.day).mapError Issue.maintenance
  let x ← (a.remaining ledger .first e.when.day).mapError Issue.maintenance
  let y ← (a.remaining ledger .second e.when.day).mapError Issue.maintenance
  let amount := x.principal+y.principal
  if amount == 0 then return .noneDue
  let mut qualified := []
  for app in applicants.eraseDups do
    if app.presented.before e.when || deadline.before app.presented || cut.before app.presented then continue
    let eligible := Delay.together [app.delivered.atTime asOf,Discharge.anyOf
      [app.cohabitingFamily.atTime asOf,app.dependentUnableToWork.atTime asOf]]
    let some accepted := eligible | throw .evidence
    if accepted then
      if app.person == e.person then throw .scope
      qualified := app.person :: qualified
  match qualified.eraseDups with
  | [who] => return .claim who amount
  | [] => return if cut.before deadline then .awaitingApplicants amount else .estate amount
  | _ => throw .recipients

def Event.healthArrears [DecidableEq Party] [DecidableEq Bank] (e : Event Party)
    (a : MaintenancePayments.Award Party) (rows : List (MaintenancePayments.Transfer Bank Place))
    (deadline cut asOf : Moment) (applicants : List (Applicant Party))
    (identityRule := ClaimTransfer.IdentityRule.unresolved) : Except Issue (Arrears Party) :=
  (e.accruedEntitlement a rows deadline cut asOf applicants).map fun
    | .claim who amount => Arrears.forRecipient a.payer who amount identityRule
    | other => other

/-- При обычном совпадении ни один допустимый путь через журнал платежей,
срок подачи и доказательства заявителей не создаёт требования к самому себе. -/
theorem Event.healthArrears_no_self_claim [DecidableEq Party] [DecidableEq Bank] (e : Event Party)
    (a : MaintenancePayments.Award Party) (rows : List (MaintenancePayments.Transfer Bank Place))
    (deadline cut asOf : Moment) (applicants : List (Applicant Party)) (amount : Nat) :
    e.healthArrears a rows deadline cut asOf applicants .ordinary ≠ .ok (.claim a.payer amount) := by
  unfold healthArrears
  cases e.accruedEntitlement a rows deadline cut asOf applicants with
  | error => simp [Except.map]
  | ok outcome =>
    cases outcome <;> simp [Except.map, Arrears.ordinary_claim_iff] <;>
      exact fun distinct equal => (distinct equal.symm).elim


end Obligations.Death
