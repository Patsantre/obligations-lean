import Obligations.SuretySubrogation
import Obligations.StatutoryTransfer

/-! Сарбаш, гл. 5, § 8, с. 279–283. Внешнее требование кредитора по ст. 399.
Один денежный долг с зачислением в наиболее раннюю часть основного долга. -/
namespace Obligations.Subsidiary
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {Key Party Act : Type}

inductive Basis (Key : Type) where | statute (id : Key) | legalAct (id : Key) | contract (id : Key)
  deriving DecidableEq

def Basis.id : Basis Key → Key
  | .statute k | .legalAct k | .contract k => k

structure Ref (Key Party : Type) where
  debt : Key
  basis : Key
  currency : Key
  creditor : Party
  principal : Party
  additional : Party
  deriving DecidableEq

inductive Issue (Key : Type) where
  | scope | chronology | incomplete | proof (id : Key) | conflict (id : Key) | allocation
  | surety (why : Surety.Issue) | recourseBasis
  deriving DecidableEq

def established (e : Evidence) (asOf : Moment) (id : Key) : Except (Issue Key) Bool :=
  (e.atTime asOf).elim (.error (.proof id)) pure

def unique [DecidableEq Key] [DecidableEq α] (id : α → Key) (rows : List α) : Except (Issue Key) (List α) := do
  let mut seen := []
  for x in rows do
    if let some prior := seen.find? (fun y => id y == id x) then
      if prior != x then throw (.conflict (id x))
    else seen := x :: seen
  return seen

/-- Полуоткрытый участок суммы в младших денежных единицах. По графику
с последовательным погашением первая непогашенная единица имеет номер paid. -/
structure Portion where
  lo : Nat
  hi : Nat
  deriving DecidableEq

def Portion.has (p : Portion) (n : Nat) := p.lo ≤ n && n < p.hi

/-- Учитывает пересечения по границам денежных частей, без перебора рублей. -/
def Portion.pieces (p : Portion) (cuts : List Portion) (use : Nat → Bool) : List Portion := Id.run do
  let inner := (cuts.bind (fun x => [x.lo,x.hi])).filter (fun x => p.lo < x && x < p.hi)
  let points := (p.lo :: p.hi :: inner).eraseDups
  let mut kept := []
  for x in points do
    if x < p.hi && use x then
      let next := points.foldl (fun n y => if x < y then min n y else n) p.hi
      kept := ⟨x,next⟩ :: kept
  return kept

def Portion.covered (p : Portion) (xs : List Portion) :=
  (p.pieces xs (fun n => xs.any (·.has n))).foldl (fun n s => n+(s.hi-s.lo)) 0

inductive PaymentKind (Key : Type) where
  | ordinary | setoff (counter : Key) | directDebit (account : Key)
  | additional (demand : Key)
  deriving DecidableEq

structure Payment (Key Party : Type) where
  ref : Ref Key Party
  id : Key
  fromParty : Party
  toParty : Party
  kind : PaymentKind Key
  amount : Nat
  posted : Moment
  known : Moment
  deriving DecidableEq

structure Ledger (Key Party : Type) where
  ref : Ref Key Party
  debt : Security.Installments Key Party
  completeThrough : Moment
  /-- Новые поступления сверх уже занесённых в исходный график. -/
  postings : List (Payment Key Party) := []

def Ledger.rows [DecidableEq Key] [DecidableEq Party] (l : Ledger Key Party) (cut asOf : Moment) :
    Except (Issue Key) (List (Payment Key Party)) := do
  let r := l.ref
  if asOf.before cut then throw .chronology
  if l.completeThrough.before cut then throw .incomplete
  if r.debt != l.debt.id || r.creditor != l.debt.creditor || r.principal != l.debt.debtor ||
      r.additional == r.principal || r.additional == r.creditor || r.principal == r.creditor then throw .scope
  let xs ← unique Payment.id (l.postings.filter (fun x => x.ref.debt == r.debt && !cut.before x.posted))
  for x in xs do
    if x.ref.basis == r.basis && x.ref != r then throw .scope
    if x.ref.currency != r.currency || x.ref.principal != r.principal || x.ref.creditor != r.creditor ||
        x.toParty != r.creditor then throw .scope
    if x.known.before x.posted then throw .chronology
    if asOf.before x.known then throw (.proof x.id)
    match x.kind with
    | .additional _ => if x.fromParty != x.ref.additional then throw .scope
    | .setoff _ | .directDebit _ => if x.fromParty != r.principal then throw .scope
    | .ordinary => pure ()
  return xs

/-- У исходных платежей известен день. Они отражаются на конец дня, в час
24. Более точные отметки заносятся в postings. -/
def Ledger.snapshot (l : Ledger Key Party) (xs : List (Payment Key Party)) (cut : Moment) :
    Security.Installments Key Party × List (Surety.Receipt Key) :=
  let debt := {l.debt with payments := l.debt.payments.filter (fun p => !cut.before ⟨p.day,24⟩)}
  let journal := (xs.filter (fun x => !cut.before x.posted)).map (fun x =>
    Surety.Receipt.mk l.ref.debt x.posted.day .principal x.amount
      (if x.kind matches .additional _ then some x.ref.basis else none))
  (debt,journal)

def Ledger.outstanding [DecidableEq Key] (l : Ledger Key Party) (xs : List (Payment Key Party)) (cut : Moment) : Portion :=
  let (debt,journal) := l.snapshot xs cut
  let paid := Security.totalBy (Surety.postedInstallments debt journal).payments cut.day
  let overdue := (Surety.loanDebt debt .binding {} cut.day journal).overduePrincipal
  ⟨paid,paid+overdue⟩

structure Demand (Key Party : Type) where
  ref : Ref Key Party
  id : Key
  byParty : Party
  toParty : Party
  served : Moment
  known : Moment
  /-- Количество уже погашенных к получению требования единиц исключается
  автоматически. offset отсчитывается от первого тогдашнего остатка. -/
  offset : Nat := 0
  amount : Nat
  /-- Последняя отметка установленного для этих обстоятельств разумного срока. -/
  respondBy : Option Moment := none
  deriving DecidableEq

structure Answer (Key Party : Type) where
  ref : Ref Key Party
  call : Key
  byParty : Party
  toParty : Party
  received : Moment
  known : Moment
  /-- Относительно начала предъявленной части требования. -/
  portion : Portion
  refused : Bool
  deriving DecidableEq

private def Demand.openParts [DecidableEq Key] [DecidableEq Party] (c : Demand Key Party)
    (thenDue : Portion) (replies : List (Answer Key Party)) (cut asOf : Moment) :
    Except (Issue Key) (List Portion) := do
  if c.byParty != c.ref.creditor || c.toParty != c.ref.principal then return []
  if c.known.before c.served || c.respondBy.any (·.before c.served) then throw .chronology
  if asOf.before c.known then throw (.proof c.id)
  let start := thenDue.lo+c.offset
  let asked : Portion := ⟨start,min thenDue.hi (start+c.amount)⟩
  let mut refused := []
  let mut answeredInTime := []
  for a in replies do
    if a.ref != c.ref || a.call != c.id || a.byParty != c.ref.principal || a.toParty != c.ref.creditor ||
        cut.before a.received then continue
    if a.received.before c.served || a.known.before a.received then throw .chronology
    if asOf.before a.known then throw (.proof c.id)
    if a.portion.hi > c.amount || a.portion.hi < a.portion.lo then throw .allocation
    let part : Portion := ⟨start+a.portion.lo,start+a.portion.hi⟩
    if a.refused then refused := part :: refused
    if c.respondBy.any (fun last => !last.before a.received) then answeredInTime := part :: answeredInTime
  let expired := c.respondBy.any (·.before cut)
  return asked.pieces (refused ++ answeredInTime) (fun n =>
    refused.any (·.has n) || (expired && !answeredInTime.any (·.has n)))

inductive Resource (Key Party : Type) where
  | counterclaim (instrument : Surety.Counterclaim Key Party)
  /-- Остаток средств, доступный по установленному праву бесспорного списания,
  на начало действия данной выписки. -/
  | account (id : Key) (balance maximum : Nat) (canDebit : Evidence)

structure Access (Key Party : Type) where
  ref : Ref Key Party
  /-- Альтернативные способы получения одной и той же имущественной суммы
  имеют общий pool. Разные pool представляют непересекающиеся источники. -/
  pool : Key
  fromTime : Moment
  through : Moment
  known : Moment
  resource : Resource Key Party

private def Access.instrument (a : Access Key Party) : PaymentKind Key :=
  match a.resource with | .counterclaim c => .setoff c.id | .account k .. => .directDebit k

private def Access.available [DecidableEq Key] [DecidableEq Party] (a : Access Key Party)
    (xs : List (Payment Key Party)) (inPool : List (Access Key Party)) (cut asOf : Moment) : Except (Issue Key) Nat := do
  if a.through.before a.fromTime || a.known.before a.fromTime then throw .chronology
  if cut.before a.fromTime || a.through.before cut then return 0
  if asOf.before a.known then throw (.proof a.pool)
  let used := xs.foldl (fun n p => if a.fromTime.before p.posted && !cut.before p.posted &&
    inPool.any (fun other => other.instrument == p.kind && !p.posted.before other.fromTime &&
      !other.through.before p.posted) then n+p.amount else n) 0
  match a.resource with
  | .counterclaim c =>
    return c.available a.ref.debt a.ref.principal a.ref.creditor cut.day - used
  | .account key cash maximum canDebit =>
    let remaining := min cash maximum - used
    if remaining == 0 then return 0
    if ← established canDebit asOf key then return remaining else return 0

structure Finding (Key : Type) where
  source : Key
  fromTime : Moment
  through : Moment
  proved : Evidence
  amount : Nat

def Finding.atTime (f : Finding Key) (cut asOf : Moment) : Except (Issue Key) Nat := do
  if f.through.before f.fromTime then throw .chronology
  if cut.before f.fromTime then return 0
  if f.through.before cut then throw (.proof f.source)
  if ← established f.proved asOf f.source then return f.amount else return 0

inductive Procedure (Key : Type) where
  | common
  /-- Общий порядок обращения плюс установленный предел недостаточности
  подлежащего взысканию имущества по применимой специальной норме. -/
  | shortfall (finding : Finding Key)
  /-- Кодекс или иной закон установил самостоятельный порядок. В деле
  определены его условия, их соблюдение и доступный в этом порядке размер. -/
  | replaces (finding : Finding Key)

structure Case (Key Party : Type) where
  ledger : Ledger Key Party
  basis : Basis Key
  applies : Evidence
  effective : Moment
  procedure : Procedure Key := .common
  calls : List (Demand Key Party) := []
  answers : List (Answer Key Party) := []
  access : List (Access Key Party) := []
  completeThrough : Moment

structure Position where
  primary : Nat
  opened : Nat
  direct : Nat
  againstAdditional : Nat
  deriving DecidableEq

def Case.direct [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (xs : List (Payment Key Party)) (cut asOf : Moment) : Except (Issue Key) Nat := do
  let mut pools : List (Key × Nat) := []
  for a in c.access do
    if a.ref != c.ledger.ref then continue
    let related := c.access.filter (fun other => other.ref == a.ref)
    if related.any (fun other => other.instrument == a.instrument && other.pool != a.pool &&
        !other.through.before a.fromTime && !a.through.before other.fromTime) then throw (.conflict a.pool)
    let n ← a.available xs (related.filter (·.pool == a.pool)) cut asOf
    let old := (pools.lookup a.pool).getD 0
    pools := (a.pool,max old n) :: pools.filter (·.1 != a.pool)
  return pools.foldl (fun n p => n+p.2) 0

/-- Объём просроченного долга, охваченный отказом или отсутствием ответа
в установленный срок, с учётом пересечения нескольких требований. -/
def Case.demandedPortion [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (xs : List (Payment Key Party)) (due : Portion) (cut asOf : Moment) : Except (Issue Key) Nat := do
  let l := c.ledger
  let r := l.ref
  let calls ← unique Demand.id (c.calls.filter (fun x => x.ref == r && !cut.before x.served))
  let mut parts := []
  for call in calls do
    parts := (← call.openParts (l.outstanding xs call.served) c.answers cut asOf) ++ parts
  return due.covered parts

def Case.position [DecidableEq Key] [DecidableEq Party] (c : Case Key Party) (cut asOf : Moment) :
    Except (Issue Key) Position := do
  let l := c.ledger
  let r := l.ref
  let xs ← l.rows cut asOf
  let due := l.outstanding xs cut
  let primary := due.hi-due.lo
  let closed : Position := ⟨primary,0,0,0⟩
  if c.completeThrough.before cut then throw .incomplete
  let key := c.basis.id
  if key != r.basis then throw .scope
  if primary == 0 || cut.before c.effective then return closed
  if !(← established c.applies asOf key) then return closed
  if let .replaces finding := c.procedure then
    let amount ← finding.atTime cut asOf
    return ⟨primary,min amount primary,0,min amount primary⟩
  let opened := min primary (← c.demandedPortion xs due cut asOf)
  if opened == 0 then return closed
  let direct := min opened (← c.direct xs cut asOf)
  let available := opened-direct
  let mut amount := available
  if let .shortfall finding := c.procedure then
    if available > 0 then amount := min available (← finding.atTime cut asOf)
  return ⟨primary,opened,direct,amount⟩

def Case.duties [DecidableEq Key] [DecidableEq Party] (c : Case Key Party) (cut asOf : Moment) (pay : Key → Nat → Act) :=
  let r := c.ledger.ref
  (c.position cut asOf).map (fun p =>
    (Money.paymentDuty r.principal r.creditor (pay r.currency) p.primary,
     Money.paymentDuty r.additional r.creditor (pay r.currency) p.againstAdditional))

/-- Проверяются также объём, форма, срок и неизрасходованный предел именно
данного поручительства. В этой выписке рассматривается основной долг. -/
def Case.suretyClaim [DecidableEq Key] [DecidableEq Party] (c : Case Key Party) (terms : Surety.Terms Key Party)
    (cut asOf : Moment) (pay : Key → Nat → Act) (otherDebts : List (Surety.Receipt Key) := [])
    (additionalCondition : Option (Finding Key) := none) :
    Except (Issue Key) (Option (Obligation Party Act)) := do
  let p ← c.position cut asOf
  let l := c.ledger
  let r := l.ref
  if !terms.selects r.debt r.principal r.creditor || terms.id != r.basis || terms.surety != r.additional then throw .scope
  let accessible ← match terms.route,additionalCondition with
    | .subsidiary,none => pure p.againstAdditional
    -- Вариант соглашения, сохраняющего общие предпосылки и добавляющего
    -- своё условие (например, безрезультатное исполнительное производство).
    | .agreedOrder,some condition => do
      if p.againstAdditional == 0 then pure 0 else (condition.atTime cut asOf).map (min p.againstAdditional)
    | _,_ => throw .scope
  let xs ← l.rows cut asOf
  terms.check |>.mapError Issue.surety
  if otherDebts.any (·.debt == r.debt) then throw .scope
  if cut.day < terms.effectiveFrom || !terms.activeOn cut.day || !terms.covers .principal then return none
  let (_,journal) := l.snapshot xs cut
  let limit := terms.remainingLimit cut.day (journal ++ otherDebts)
  return Money.paymentDuty r.additional r.creditor (pay r.currency)
    (limit.elim accessible (min accessible))

end Obligations.Subsidiary
