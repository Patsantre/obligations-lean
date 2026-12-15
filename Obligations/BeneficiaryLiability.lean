import Obligations.GuaranteeReview

/-! Сарбаш, гл. 3, § 20, с. 187–188. Убытки от действий бенефициара.
В деле различаются установленное нарушение, последствия для каждого
потерпевшего и фактически полученное возмещение одного и того же вреда. -/
namespace Obligations.IndependentGuarantee.BeneficiaryLiability
open Variation Presentation

variable {Key Party : Type}

inductive Basis where
  | unjustifiedDemand | unreliableAnnex (packet position : Nat)
  deriving DecidableEq

/-- Итог правовой оценки на указанную дату. Пустой список означает, что
оба основания отвергнуты. Непроверенное утверждение стороны сюда не вносится. -/
structure Finding where
  knownAt : Moment
  grounds : List Basis
  /-- Сколько из всей выплаты было бы произведено и без установленных
  нарушений. Для расчёта нужны факты основного отношения и причинная связь. -/
  payableAnyway : Option Nat := none
  deriving DecidableEq

inductive Victim where | guarantor | principal deriving DecidableEq
inductive Causation where | attributable (basis : Basis) | unrelated | unresolved deriving DecidableEq

structure Expense where
  victim : Victim
  incurred : Moment
  amount : Nat
  cause : Causation
  deriving DecidableEq

inductive Head (Key : Type) where | capital | expense (id : Key) deriving DecidableEq

structure Restoration (Key : Type) where
  victim : Victim
  head : Head Key
  atTime : Moment
  amount : Nat
  deriving DecidableEq

structure Shares where
  bank : Nat
  principal : Nat
  surety : Nat
  deriving DecidableEq

structure Dossier (Key Party : Type) where
  guarantee : Key
  demand : Key
  /-- Бенефициар, которому вменяется конкретное предъявление. -/
  respondent : Party
  /-- При нескольких редакциях обозначается конкретное вменяемое заявление. -/
  versionSent : Option Moment := none
  findings : List Finding := []
  /-- Для частично оправданной выплаты доли могут быть установлены
  назначением платежей. Каждая запись относится к конкретному балансу. -/
  allocation : Shares → Nat → Option Shares := fun _ _ => none
  /-- Записи одной валюты по этому предъявлению. Ключ проводки включает
  её источник и часть платежа, как в выписке Recourse. Повторный импорт
  одной проводки сохраняет этот ключ. -/
  expenses : List (Key × Expense) := []
  restored : List (Key × Restoration Key) := []

inductive Issue where
  | guarantee (why : Variation.Error) | filing (why : Presentation.Issue)
  | wrongCase | findingUnknown | conflictingEvidence | conductUnproved | causalAmount
  | attribution | reimbursement | lossCause | doubleRecovery
  deriving DecidableEq

/-- Частный источник для дела о возврате неотработанного аванса. Основание
и срок возврата установлены отдельно, сумма берётся из исполнения поставки
к предъявлению. Квалификация причинной связи остаётся в Finding. -/
def supportedAdvance [DecidableEq Key] [DecidableEq Party] (f : Variation.File Key Party) (id : Key)
    (supply : Supply Key Party Act) (refund : Independence.RefundStatus) (asOf : Moment) : Except Issue Nat := do
  let g ← f.originalTerms.mapError Issue.guarantee
  let _ ← (supply.caseFor g f.caseData (fun _ => none)).mapError (fun e => Issue.guarantee (.source e))
  let raw ← (f.caseData.filing g.id id (some (.atMoment asOf))).mapError (fun e => Issue.guarantee (.source e))
  let .complete filed _ ← (f.filingStatus id asOf).mapError Issue.guarantee | throw .conductUnproved
  match refund with
  | .unresolved => throw .causalAmount
  | .notPresentlyPayable => return 0
  | .dueFrom day =>
    if filed.day < day then return 0
    let some balance := supply.amount .unearnedAdvance filed.day | throw .causalAmount
    return min raw.requested balance

private def distinctRows [DecidableEq Key] [DecidableEq V] (rows : List (Key × V)) :
    Except Issue (List (Key × V)) := do
  let mut unique : List (Key × V) := []
  for (id,v) in rows do
    if let some old := unique.lookup id then
      if old != v then throw .conflictingEvidence
    else unique := (id,v) :: unique
  return unique.reverse

/-- Для одной даты сравниваем установленную сумму и состав оснований.
Перестановка и повтор основания в записи не меняют содержание вывода. -/
def Finding.sameConclusion (a b : Finding) : Bool :=
  a.payableAnyway == b.payableAnyway &&
    (a.grounds.all (fun g => decide (g ∈ b.grounds)) &&
     b.grounds.all (fun g => decide (g ∈ a.grounds)))

private def findingAt (facts : List Finding) (asOf : Moment) : Except Issue Finding := do
  let known := facts.filter fun f => byTime f.knownAt asOf
  let mut latest : Option Finding := none
  for f in known do
    if latest.all (fun prior => prior.knownAt.before f.knownAt) then latest := some f
  let some last := latest | throw .findingUnknown
  if known.any (fun f => f.knownAt = last.knownAt && !f.sameConclusion last) then throw .conflictingEvidence
  return last

private def conductAt [DecidableEq Key] [DecidableEq Party] (f : Variation.File Key Party) (raw : Filing Key Party)
    (basis : Basis) (knownAt : Moment) : Except Issue Moment := do
  let packet ← match basis with
    | .unjustifiedDemand => pure raw.main
    | .unreliableAnnex n pos => do
      let some p := (raw.main :: raw.additions)[n]? | throw .conductUnproved
      if !raw.related p || p.annexes[pos]?.isNone then throw .conductUnproved
      pure p
  let .atTime t ← (packet.arrival (.atMoment knownAt)).mapError Issue.filing | throw .conductUnproved
  let state ← (f.stateAt packet.sent).mapError Issue.guarantee
  if state.holders.any (fun h => h.1 = packet.sent) || packet.fromParty != state.holderAt packet.sent then
    throw .conductUnproved
  return t

def Shares.total (s : Shares) := s.bank + s.principal + s.surety

/-- Из всей фактической выплаты выделяется причинённая нарушением часть.
При единственном распределении пометка проводки излишня. -/
def allocate (pockets : Shares) (loss : Nat) (proved : Option Shares) : Except Issue Shares := do
  if loss > pockets.total then throw .causalAmount
  let low := fun n => n - (pockets.total - loss)
  let definite : Shares := ⟨low pockets.bank,low pockets.principal,low pockets.surety⟩
  let some s := proved.orElse (fun _ => if definite.total = loss then some definite else none)
    | throw .attribution
  if s.total != loss || s.bank > pockets.bank || s.principal > pockets.principal || s.surety > pockets.surety then
    throw .attribution
  return s

theorem allocationConserves (p s : Shares) (loss : Nat) (proof : Option Shares)
    (ok : allocate p loss proof = .ok s) : s.total = loss := by
  unfold allocate at ok
  split at ok <;> simp_all [bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw]
  split at ok <;> try simp_all
  split at ok <;> simp_all

private def insertTime (t : Moment) : List Moment → List Moment
  | [] => [t]
  | x :: xs => if t = x then x :: xs else if t.before x then t :: x :: xs else x :: insertTime t xs

/-- Проводки без назначения относятся к единственному непогашенному
требованию. Названные проводки одной даты учитываются раньше безымянных. -/
private def returnsFor [DecidableEq Key] (book : Recovery Party Key) (id : Key) :
    Except Issue (Nat × Nat) := do
  let stamps := book.returns.foldl (fun l r => insertTime r.atTime l) []
  let allIds := (book.outlays.map RecoveryLine.demand).eraseDups
  let mut posted : List (Key × Nat) := []
  let mut principal := 0
  let mut surety := 0
  for t in stamps do
    let gross := fun k => book.outlays.foldl (fun n r =>
      if r.demand = k && byTime r.atTime t then n + r.reimbursable else n) 0
    let balance := fun (history : List (Key × Nat)) k =>
      gross k - history.foldl (fun n x => if x.1 = k then n + x.2 else n) 0
    let rows := book.returns.filter fun r => r.atTime = t && r.amount > 0
    let mut unassigned := []
    for r in rows do
      if let some k := r.demand then
        if r.amount > balance posted k then throw .reimbursement
        posted := (k,r.amount) :: posted
        if k = id then
          if r.payer = .principal then principal := principal + r.amount else surety := surety + r.amount
      else unassigned := r :: unassigned
    if unassigned.isEmpty then continue
    let free := allIds.map (fun k => (k,balance posted k)) |>.filter (fun x => x.2 > 0)
    let total := unassigned.foldl (fun n r => n + r.amount) 0
    let direct := unassigned.foldl (fun n r => if r.payer = .principal then n + r.amount else n) 0
    match free with
    | [(k,n)] =>
      if n < total then throw .reimbursement
      posted := (k,total) :: posted
      if k = id then
        principal := principal + direct
        surety := surety + (total - direct)
    | _ =>
      if total != free.foldl (fun n x => n + x.2) 0 || (direct != 0 && direct != total) then throw .reimbursement
      let here := (free.lookup id).getD 0
      if direct = total then principal := principal + here else surety := surety + here
      posted := free ++ posted
  return (principal,surety)

structure Award (Party Key : Type) where
  paymentLoss : Shares
  /-- Предел дальнейшего фактического получения банком в счёт этой выплаты
  по всем основаниям вместе. При отвергнутых основаниях § 20 не рассчитывается. -/
  bankCapitalCeiling : Option Nat
  bankBalance : Nat
  principalBalance : Nat
  toGuarantor : Option (Obligation Party (Transfer Key))
  toPrincipal : Option (Obligation Party (Transfer Key))

private def net (amount previous : Nat) : Except Issue Nat := do
  if previous > amount then throw .doubleRecovery
  return amount - previous

private structure Exposure where
  pockets : Shares
  loss : Nat

private def exposureAt [DecidableEq Key] (book : Recovery Party Key) (id : Key)
    (causes : List (Basis × Moment)) (proper : Option Nat) (throughTime : Moment) : Except Issue Exposure := do
  let available := book.outlays.filter fun r => byTime r.atTime throughTime
  let lines := available.filter fun r => r.demand = id
  let paid := lines.foldl (fun n r => n + r.paid) 0
  if paid = 0 then
    if book.returns.any (fun r => r.demand = some id && r.amount > 0 && byTime r.atTime throughTime) then
      throw .reimbursement
    return ⟨⟨0,0,0⟩,0⟩
  let after := lines.foldl (fun n r => if causes.any (fun x => byTime x.2 r.atTime) then n + r.paid else n) 0
  let (p,s) ← returnsFor {book with outlays := available,returns := book.returns.filter (fun r => byTime r.atTime throughTime)} id
  if p+s > paid then throw .reimbursement
  let pockets : Shares := ⟨paid-p-s,p,s⟩
  if after = 0 then return ⟨pockets,0⟩
  let some legitimate := proper | throw .causalAmount
  return ⟨pockets,min after (paid - legitimate)⟩

def restorationRows [DecidableEq Key] (rows : List (Key × Restoration Key)) (asOf : Moment) :=
  distinctRows (rows.filter fun r => byTime r.2.atTime asOf && r.2.amount > 0)

def reusedReceipt [DecidableEq Key] (credits : List (Key × Restoration Key))
    (reimbursements : List (Key × Reimbursement Key)) (asOf : Moment) :=
  credits.any (fun c => reimbursements.any (fun r =>
    r.1 = c.1 && r.2.amount > 0 && byTime r.2.atTime asOf))

def restoredBy [DecidableEq Key] (credits : List (Key × Restoration Key))
    (victim : Victim) (head : Head Key) (t : Moment) :=
  credits.foldl (fun n r =>
    if r.2.victim = victim && r.2.head = head && byTime r.2.atTime t then n + r.2.amount else n) 0

/-- Оценивается остаток по ст. 375.1 на определённую дату. Самостоятельное
право поручителя и регресс к нему данным расчётом не устанавливаются. -/
def assess [DecidableEq Key] [DecidableEq Party] (f : Variation.File Key Party) (m : Recourse Key Party)
    (d : Dossier Key Party) (asOf : Moment) : Except Issue (Award Party Key) := do
  let g ← f.originalTerms.mapError Issue.guarantee
  let .money _ := g.subject | throw .wrongCase
  if d.guarantee != g.id then throw .wrongCase
  let whenAt := d.versionSent.getD asOf
  if asOf.before whenAt then throw .conductUnproved
  let raw ← (f.caseData.filing g.id d.demand (some (.atMoment whenAt))).mapError (fun e => Issue.guarantee (.source e))
  if d.versionSent.any (· != raw.main.sent) then throw .wrongCase
  if d.versionSent.isNone then
    let history ← (f.caseData.correction g.id d.demand).mapError (fun e => Issue.guarantee (.source e))
    if history.any (fun h => h.earlier.any (fun r => r.version.main.sent.before raw.main.sent)) then throw .conductUnproved
  if raw.main.fromParty != d.respondent || raw.main.toParty != g.guarantor || raw.subject != g.subject then throw .wrongCase
  let finding ← findingAt d.findings asOf
  let causes ← finding.grounds.mapM fun b => do return (b,← conductAt f raw b finding.knownAt)
  let empty : Shares := ⟨0,0,0⟩
  let credits ← restorationRows d.restored asOf
  if let some reimbursements := m.credits then
    if reusedReceipt credits reimbursements asOf then throw .doubleRecovery
  let recoveredBy := restoredBy credits
  let recovered := fun victim head => recoveredBy victim head asOf
  let mut paymentLoss := empty
  let mut ceiling := none
  if !causes.isEmpty then
    let book ← (f.performanceRecovery m asOf).mapError fun
      | .repaymentAllocation => Issue.reimbursement
      | e => Issue.guarantee e
    let valueAt := exposureAt book d.demand causes finding.payableAnyway
    for c in credits do
      if c.2.head = .capital then
        let atCredit ← valueAt c.2.atTime
        let b := recoveredBy .guarantor .capital c.2.atTime
        let p := recoveredBy .principal .capital c.2.atTime
        if b > atCredit.pockets.bank || p > atCredit.pockets.principal || b+p > atCredit.loss then throw .doubleRecovery
        if let some exact := d.allocation atCredit.pockets atCredit.loss then
          let shares ← allocate atCredit.pockets atCredit.loss (some exact)
          if b > shares.bank || p > shares.principal then throw .doubleRecovery
    let current ← valueAt asOf
    paymentLoss ← allocate current.pockets current.loss (d.allocation current.pockets current.loss)
    ceiling := some (← net current.pockets.bank (recovered .guarantor .capital))
  let mut bank ← net paymentLoss.bank (recovered .guarantor .capital)
  let mut principal ← net paymentLoss.principal (recovered .principal .capital)
  let expenses ← distinctRows (d.expenses.filter fun e => byTime e.2.incurred asOf)
  for c in credits do
    if let .expense id := c.2.head then
      let some e := expenses.lookup id | throw .doubleRecovery
      if c.2.atTime.before e.incurred || c.2.victim != e.victim then throw .doubleRecovery
  for (id,e) in expenses do
    let causal ← match e.cause with
      | .unrelated => pure false
      | .unresolved => if e.amount = 0 || !causes.any (fun x => byTime x.2 e.incurred) then pure false else throw .lossCause
      | .attributable b => pure ((causes.lookup b).any (fun t => byTime t e.incurred))
    let amt ← net (if causal then e.amount else 0) (recovered e.victim (.expense id))
    if e.victim = .guarantor then bank := bank + amt else principal := principal + amt
  let duty := fun who n => Money.paymentDuty d.respondent who (Transfer.mk g.subject) n
  return ⟨paymentLoss,ceiling,bank,principal,duty g.guarantor bank,duty g.principal principal⟩

end Obligations.IndependentGuarantee.BeneficiaryLiability
