import Obligations.Security
import Obligations.SuretyExtinction

/-! Сарбаш, гл. 3, §§ 27–28, с. 203–207. Расчёт по одному соглашению.
Идентификатор требования обозначает отдельный долг или установленную часть.
Проводки отражают действительные перечисления, события — установленные факты. -/
namespace Obligations.SecurityPayment
open Surety (Moment)
variable {Key Party : Type}

inductive Asset (Key : Type) where
  | money (currency : Key) | shares (issueId : Key) | bonds (issueId : Key)
  | otherSecurity (kind : Key) | goods (grade : Key) | individual (item : Key)
  deriving DecidableEq

structure Delivery (Key : Type) where
  asset : Asset Key
  quantity : Nat
  deriving DecidableEq

inductive Basis where
  | payment | loss | penalty | difference1062 | delivery
  /-- Платёж из выписки по денежному обязательству. amount содержит сумму
  к уплате, а deferred — оставшуюся часть с ненаступившим сроком. -/
  | scheduledPayment (deferred : Nat)
  deriving DecidableEq

structure Debt (Key Party : Type) where
  id : Key
  debtor : Party
  creditor : Party
  asset : Asset Key
  /-- Весь размер отдельного денежного требования или количества к передаче
  до зачтённых выпиской исполнений. Для ст. 1062 применимость п. 2 установлена. -/
  amount : Nat
  basis : Basis
  deriving DecidableEq

/-- Оба остатка берутся из одного среза денежного обязательства. Платежи,
учтённые в исходном срезе, повторно в журнал обеспечения не вносятся. -/
def Debt.ofPosition (p : Security.Position Key Party) (cash : Key) : Debt Key Party :=
  ⟨p.id,p.debtor,p.creditor,.money cash,p.due,.scheduledPayment (p.balance - p.due)⟩

/-- Уже установленное соотношение неустойки и убытков (§ 5). У каждого
требования своя проводка; в обеспеченный долг попадает возмещаемая часть убытков. -/
def Debt.ofCompensation (penaltyId lossId cash : Key) (debtor creditor : Party)
    (award : Penalty.Compensation) : Debt Key Party × Debt Key Party :=
  (⟨penaltyId,debtor,creditor,.money cash,award.penalty,.penalty⟩,
   ⟨lossId,debtor,creditor,.money cash,award.damages,.loss⟩)

inductive Mode where | automatic | onInstruction deriving DecidableEq

structure Rule (Key : Type) where
  debt : Key
  condition : Key
  mode : Mode := .automatic
  limit : Option Nat := none
  alsoWhen : List Key := []

inductive Change where
  | add (amount : Nat) | releaseUpTo (amount : Nat) | setRequired (level : Nat)
  deriving DecidableEq
inductive OnEnd (Key : Type) where | giveBack | applyTo (otherDebt : Key) deriving DecidableEq
inductive InterestBase where | held | untilReturned deriving DecidableEq
inductive DayBalance where | opening | closing deriving DecidableEq

structure InterestClause where
  base : InterestBase := .held
  dayBalance : DayBalance := .opening
  fromExclusive : Nat
  lastDay : Option Nat := none

structure Terms (Key Party : Type) where
  id : Key
  giver : Party
  holder : Party
  asset : Asset Key
  starts : Moment
  initial : Nat
  rules : List (Rule Key)
  /-- Первый момент вне срока для наступления новых обстоятельств. -/
  firstOutside : Option Moment := none
  onEnd : OnEnd Key := .giveBack
  /-- Сроки, прямо порождающие перечисленные последствия по договору. -/
  calendar : List (Moment × Key) := []
  changes : List (Key × Change) := []
  /-- При конкуренции автоматических списаний договор устанавливает
  очерёдность списка rules. Иначе для недостаточной суммы нужен выбор. -/
  priorityAgreed : Bool := false
  interest : Option InterestClause := none

inductive Purpose (Key : Type) where | fund | giveBack | pay (debt : Key) | interest deriving DecidableEq

structure Receipt (Key Party : Type) where
  payer : Party
  recipient : Party
  asset : Asset Key
  quantity : Nat
  purpose : Purpose Key
  deriving DecidableEq

inductive Event (Key Party : Type) where
  | receipt (value : Receipt Key Party) | arises (debt : Debt Key Party)
  /-- Следующий срез по тому же графику. Установлено, какая часть уменьшения
  остатка с предыдущего среза уже проведена в журнале обеспечения. -/
  | reconciledPosition (debt : Debt Key Party) (overlap : Nat)
  | fact (condition : Key)
  | instruct (actor : Party) (debt : Key) (maximum : Nat)
  | extinguish (debt : Key)
  /-- Установлен конец всего согласованного обеспечения, включая
  оставшиеся основания. Окончание аренды само по себе здесь не подставляется. -/
  | endCoverage
  deriving DecidableEq

structure Entry (Key Party : Type) where
  agreement : Key
  id : Key
  atTime : Moment
  event : Event Key Party
  deriving DecidableEq

structure File (Key Party : Type) where
  terms : Terms Key Party
  journal : List (Entry Key Party)

inductive Issue where
  | asset | terms | conflictingRecord | order | chronology | unknownDebt
  | conflictingDebt | reconcilePayments | wrongTransfer | excessPayment | allocation | interestTerms
  deriving DecidableEq

structure DebtAccount (Key Party : Type) where
  debt : Debt Key Party
  directlyPaid : Nat := 0
  /-- Полученная сверх остатка сумма требует своего основания. -/
  excessDirect : Nat := 0
  fromFund : Nat := 0
  dischargedOtherwise : Nat := 0
  /-- Накопленная сумма исполнений из журнала, уже включённая в срез долга. -/
  inPosition : Nat := 0
  deriving DecidableEq

private def DebtAccount.sincePosition (d : DebtAccount Key Party) : Nat :=
  d.directlyPaid + d.fromFund + d.dischargedOtherwise - d.inPosition

/-- Сумма, уже подлежащая исполнению. -/
def DebtAccount.remaining (d : DebtAccount Key Party) : Nat := d.debt.amount - d.sincePosition

/-- Весь непогашенный долг, включая платежи с ненаступившим сроком. -/
def DebtAccount.outstanding (d : DebtAccount Key Party) : Nat :=
  match d.debt.basis with
  | .scheduledPayment deferred => d.debt.amount + deferred - d.sincePosition
  | _ => d.remaining

/-- Перенос исходного среза сохраняет обе суммы для любого графика. -/
theorem ofPositionBalances (p : Security.Position Key Party) (cash : Key) :
    let a : DebtAccount Key Party := {debt := Debt.ofPosition p cash}
    a.remaining = p.due ∧ a.outstanding = p.balance := by
  have h := p.withinBalance
  simp [DebtAccount.remaining, DebtAccount.outstanding, DebtAccount.sincePosition, Debt.ofPosition]
  omega

def DebtAccount.claim (d : DebtAccount Key Party) :=
  Money.paymentDuty d.debt.debtor d.debt.creditor (Delivery.mk d.debt.asset) d.remaining

structure Fund where
  received : Nat := 0
  held : Nat := 0
  toReturn : Nat := 0
  returned : Nat := 0
  used : Nat := 0
  toContribute : Nat := 0
  balanced : received = held + toReturn + returned + used := by decide
  deriving DecidableEq

def Fund.release (f : Fund) (amount : Nat) : Fund :=
  let part := min f.held amount
  {f with held := f.held-part,toReturn := f.toReturn+part
          balanced := by have h := f.balanced; dsimp [part]; omega}

def Fund.receive (f : Fund) (amount : Nat) : Fund :=
  {f with received := f.received+amount, held := f.held+amount, toContribute := f.toContribute-amount
          balanced := by have h := f.balanced; omega}

def Fund.repay (f : Fund) (amount : Nat) (within : amount ≤ f.toReturn) : Fund :=
  {f with toReturn := f.toReturn-amount,returned := f.returned+amount
          balanced := by have h := f.balanced; omega}

def Fund.use (f : Fund) (debt : Nat) : Fund :=
  let d := Security.draw f.held debt
  {f with held := d.heldAfter,used := f.used+d.credited
          balanced := by have h := f.balanced; dsimp [d, Security.draw]; omega}

structure State (Key Party : Type) where
  fund : Fund := {}
  debts : List (Key × DebtAccount Key Party) := []
  facts : List Key := []
  observed : List Key := []
  endedDebts : List Key := []
  closed : Bool := false
  interestPaid : Nat := 0

theorem fundsAccounted (s : State Key Party) :
    s.fund.held + s.fund.toReturn + s.fund.returned + s.fund.used = s.fund.received :=
  s.fund.balanced.symm

def State.refund (s : State Key Party) (t : Terms Key Party) :=
  Money.paymentDuty t.holder t.giver (Delivery.mk t.asset) s.fund.toReturn

def State.contribution (s : State Key Party) (t : Terms Key Party) :=
  Money.paymentDuty t.giver t.holder (Delivery.mk t.asset) s.fund.toContribute

private def State.put [DecidableEq Key] (s : State Key Party) (d : DebtAccount Key Party) : State Key Party :=
  {s with debts := (d.debt.id,d) :: s.debts.filter (fun x => x.1 != d.debt.id)}

/-- Новый срез того же графика сохраняет проводки журнала. Если остаток
уменьшился и в журнале тоже есть исполнение, для зачёта нужна сверка
источников. Без неё один платёж можно было бы вычесть дважды. -/
private def State.registerDebt [DecidableEq Key] [DecidableEq Party] (s : State Key Party)
    (d : Debt Key Party) (overlap : Option Nat := none) : Except Issue (State Key Party) := do
  if s.endedDebts.contains d.id then throw .chronology
  let some prior := s.debts.lookup d.id | do
    if overlap.isSome then throw .reconcilePayments
    return s.put {debt := d}
  if prior.debt = d && overlap.isNone then return s
  let .scheduledPayment oldDeferred := prior.debt.basis | throw .conflictingDebt
  let .scheduledPayment deferred := d.basis | throw .conflictingDebt
  let oldBalance := prior.debt.amount + oldDeferred
  let balance := d.amount + deferred
  if prior.debt.debtor != d.debtor || prior.debt.creditor != d.creditor ||
      prior.debt.asset != d.asset || oldBalance < balance || oldDeferred < deferred then
    throw .conflictingDebt
  -- Остаток должен вместить все исполнения из журнала, ещё не вошедшие
  -- в выписку. Совпавшая сумма ограничена уменьшением исходного долга.
  let least := prior.sincePosition - balance
  let most := min (oldBalance - balance) prior.sincePosition
  let shared := overlap.getD least
  if (overlap.isNone && least != most) || shared < least || most < shared then
    throw .reconcilePayments
  return s.put {prior with debt := d, inPosition := prior.inPosition + shared}

def eligibleDebt [DecidableEq Key] [DecidableEq Party] (t : Terms Key Party) (d : Debt Key Party) : Bool :=
  d.debtor == t.giver && d.creditor == t.holder && d.asset == t.asset &&
    match d.asset,d.basis with
    | .individual _,_ | .money _,.delivery => false
    | .money _,_ | _,.delivery => true
    | _,_ => false

/-- Одно списание одновременно уменьшает удерживаемый фонд и остаток
именно погашаемого долга; сумма ограничена обоими остатками. -/
def State.applyCredit [DecidableEq Key] [DecidableEq Party] (s : State Key Party) (t : Terms Key Party)
    (id : Key) (maximum : Nat) : State Key Party := Id.run do
  let some debt := s.debts.lookup id | return s
  if !eligibleDebt t debt.debt then return s
  let draw := Security.draw s.fund.held (min maximum debt.remaining)
  let updated := s.put {debt with fromFund := debt.fromFund+draw.credited}
  return {updated with fund := s.fund.use (min maximum debt.remaining)}

/-- Следующее распоряжение читает из журнала тот же счёт с увеличенной
на фактическое списание графой исполнения из фонда. -/
theorem creditLookup [DecidableEq Key] [DecidableEq Party] (s : State Key Party)
    (t : Terms Key Party) (id : Key) (maximum : Nat) (d : DebtAccount Key Party)
    (found : s.debts.lookup id = some d) (key : d.debt.id = id) :
    (s.applyCredit t id maximum).debts.lookup id = some {d with fromFund := d.fromFund +
      (if eligibleDebt t d.debt then min s.fund.held (min maximum d.remaining) else 0)} := by
  cases h : eligibleDebt t d.debt <;> simp [State.applyCredit,State.put,found,key,h,Id.run,Security.draw]

theorem otherAssetIsPreserved [DecidableEq Key] [DecidableEq Party] (s : State Key Party)
    (t : Terms Key Party) (id : Key) (maximum : Nat) (d : DebtAccount Key Party)
    (found : s.debts.lookup id = some d) (different : d.debt.asset ≠ t.asset) :
    s.applyCredit t id maximum = s := by
  simp [State.applyCredit,found,eligibleDebt,different,Id.run]

/-- Один и тот же зачёт отражается в фонде и в требовании. Предпосылка
о перекрытии означает, что исходный срез мог учесть только состоявшиеся
платежи. Отложенные взносы остаются в полном остатке. -/
theorem creditBalances [DecidableEq Key] [DecidableEq Party] (s : State Key Party)
    (t : Terms Key Party) (id : Key) (maximum : Nat) (d : DebtAccount Key Party)
    (found : s.debts.lookup id = some d) (key : d.debt.id = id)
    (overlap : d.inPosition ≤ d.directlyPaid + d.fromFund + d.dischargedOtherwise) :
    let next := s.applyCredit t id maximum
    let used := if eligibleDebt t d.debt then min s.fund.held (min maximum d.remaining) else 0
    ∃ updated, next.debts.lookup id = some updated ∧ updated.remaining + used = d.remaining ∧
      updated.outstanding + used = d.outstanding ∧ next.fund.held + used = s.fund.held ∧
      next.fund.used = s.fund.used + used ∧ next.refund t = s.refund t := by
  cases eligible : eligibleDebt t d.debt with
  | false => simp [State.applyCredit,found,eligible,Id.run]
  | true =>
    simp [State.applyCredit,found,eligible,State.put,Id.run,key,Fund.use,Security.draw,State.refund]
    cases basis : d.debt.basis <;>
      simp [DebtAccount.remaining,DebtAccount.outstanding,DebtAccount.sincePosition,basis] <;> omega

private def triggered [DecidableEq Key] (facts : List Key) (r : Rule Key) : Bool :=
  facts.contains r.condition || r.alsoWhen.any facts.contains

private def allowed [DecidableEq Key] [DecidableEq Party] (s : State Key Party) (t : Terms Key Party)
    (r : Rule Key) : Nat := Id.run do
  let some d := s.debts.lookup r.debt | return 0
  if !triggered s.facts r || !eligibleDebt t d.debt then return 0
  return min d.remaining (r.limit.map (· - d.fromFund) |>.getD d.remaining)

private def automatic [DecidableEq Key] [DecidableEq Party] (s : State Key Party) (t : Terms Key Party) :
    Except Issue (State Key Party) := do
  let ready := (t.rules.filter fun r => r.mode = .automatic).map (fun r => (r.debt,allowed s t r))
    |>.filter (fun x => x.2 > 0)
  if !t.priorityAgreed && s.fund.held > 0 && ready.length > 1 &&
      ready.foldl (fun n x => n+x.2) 0 > s.fund.held then throw .allocation
  return ready.foldl (fun st r => st.applyCredit t r.1 r.2) s

private def State.close [DecidableEq Key] [DecidableEq Party] (s : State Key Party) (t : Terms Key Party) :
    State Key Party :=
  let applied := match t.onEnd with
    | .giveBack => s
    | .applyTo id => s.applyCredit t id s.fund.held
  {applied with closed := true, fund := {(applied.fund.release applied.fund.held) with toContribute := 0}}

private def State.record [DecidableEq Key] [DecidableEq Party] (s : State Key Party) (t : Terms Key Party)
    (r : Receipt Key Party) : Except Issue (State Key Party) := do
  let f := s.fund
  match r.purpose with
  | .fund =>
    if r.payer != t.giver || r.recipient != t.holder || r.asset != t.asset then throw .wrongTransfer
    let next := f.receive r.quantity
    return {s with fund := if s.closed then next.release r.quantity else next}
  | .giveBack =>
    if r.payer != t.holder || r.recipient != t.giver || r.asset != t.asset then throw .wrongTransfer
    if h : r.quantity ≤ f.toReturn then return {s with fund := f.repay r.quantity h}
    throw .excessPayment
  | .interest =>
    if r.payer != t.holder || r.recipient != t.giver || r.asset != t.asset then throw .wrongTransfer
    let .money _ := t.asset | throw .interestTerms
    return {s with interestPaid := s.interestPaid+r.quantity}
  | .pay id =>
    let some d := s.debts.lookup id | throw .unknownDebt
    if r.payer != d.debt.debtor || r.recipient != d.debt.creditor || r.asset != d.debt.asset then throw .wrongTransfer
    let applied := min d.outstanding r.quantity
    return s.put {d with directlyPaid := d.directlyPaid+applied,excessDirect := d.excessDirect+(r.quantity-applied)}

private def State.observe [DecidableEq Key] (s : State Key Party) (t : Terms Key Party) (key : Key)
    (inWindow : Bool) (scheduled := false) :
    State Key Party := Id.run do
  if !scheduled && s.observed.contains key then return s
  let mut fund := s.fund
  for (condition,change) in t.changes do
    if condition = key then
      match change with
      | .add n => fund := {fund with toContribute := fund.toContribute+n}
      | .releaseUpTo n => fund := fund.release n
      | .setRequired level =>
        let resized := fund.release (fund.held-level)
        fund := {resized with toContribute := level-resized.held}
  return {s with facts := if inWindow then s.facts.insert key else s.facts,
                 observed := s.observed.insert key, fund}

private def State.finished [DecidableEq Key] (s : State Key Party) (id : Key) : Bool :=
  s.endedDebts.contains id || (s.debts.lookup id).any (fun d => d.outstanding = 0)

private def State.pending [DecidableEq Key] [DecidableEq Party] (s : State Key Party)
    (t : Terms Key Party) (r : Rule Key) : Bool :=
  if !triggered s.facts r || s.finished r.debt || r.limit = some 0 then false
  else match s.debts.lookup r.debt with
    | none => true
    | some d => eligibleDebt t d.debt && r.limit.all (fun cap => d.fromFund < cap)

/-- Договорные изменения на указанную дату вступают в силу до расчёта списаний
на этот момент. Для двух самостоятельных проводок нужен порядок внутри дня. -/
private def step [DecidableEq Key] [DecidableEq Party] (s : State Key Party) (t : Terms Key Party)
    (atTime : Moment) (e : Option (Event Key Party)) : Except Issue (State Key Party) := do
  let mut st := s
  let before := atTime.before t.starts
  if before then
    match e with
    | some (.arises _) | some (.reconciledPosition ..) | some (.extinguish _) | some (.receipt {purpose := .pay _, ..}) => pure ()
    | _ => throw .chronology
  if atTime = t.starts then st := {st with fund := {st.fund with toContribute := t.initial}}
  let inWindow := !before && t.firstOutside.all atTime.before
  if !before && !inWindow && !st.closed && !t.rules.any (st.pending t) then st := st.close t
  if !st.closed && !before then
    let stages := (t.calendar.filter (fun entry => entry.1 = atTime)).map Prod.snd
    for key in stages.eraseDups do
      st := st.observe t key inWindow (scheduled := true)
  match e with
  | some (.receipt r) => st ← st.record t r
  | some (.arises d) => st ← st.registerDebt d
  | some (.reconciledPosition d overlap) => st ← st.registerDebt d (some overlap)
  | some (.fact key) => if !st.closed && !before then st := st.observe t key inWindow
  | some (.instruct actor debt maximum) =>
    if !st.closed && actor = t.holder then
      if let some rule := t.rules.find? (fun r => r.debt = debt && r.mode = .onInstruction) then
        st := st.applyCredit t debt (min maximum (allowed st t rule))
  | some (.extinguish id) =>
    if let some d := st.debts.lookup id then
      st := st.put {d with dischargedOtherwise := d.dischargedOtherwise + d.outstanding}
    st := {st with endedDebts := id :: st.endedDebts}
  | _ => pure ()
  if !before && !st.closed then
    st ← automatic st t
    let allEnded := t.rules.all (fun r => st.finished r.debt)
    if e = some .endCoverage || allEnded || (!inWindow && !t.rules.any (st.pending t)) then
      st := st.close t
  return st

inductive Cut where | at (time : Moment) | endOfDay (day : Nat)

def Cut.includes (cut : Cut) (t : Moment) : Bool :=
  match cut with | .at now => !now.before t | .endOfDay d => t.day ≤ d

private def insertTime (t : Moment) : List Moment → List Moment
  | [] => [t]
  | x :: xs => if t = x then x :: xs else if t.before x then t :: x :: xs else x :: insertTime t xs

structure History (Key Party : Type) where
  /-- Новые состояния первыми, поэтому поиск выбирает ближайшее предшествующее. -/
  snapshots : List (Moment × State Key Party) := []

def History.atCut (h : History Key Party) (cut : Cut) : State Key Party :=
  ((h.snapshots.find? fun x => cut.includes x.1).map Prod.snd).getD {}

def File.history [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (cut : Cut) :
    Except Issue (History Key Party) := do
  let t := f.terms
  if t.rules.isEmpty || (t.rules.map Rule.debt).eraseDups.length != t.rules.length ||
      t.firstOutside.any (fun x => !t.starts.before x) || t.calendar.any (fun x => x.1.before t.starts)
      then throw .terms
  if let .individual _ := t.asset then throw .asset
  let mut seen : List (Key × Entry Key Party) := []
  let mut dates := [t.starts] ++ t.firstOutside.toList ++ t.calendar.map Prod.fst
  for row in f.journal do
    if row.agreement = t.id && cut.includes row.atTime then
      if let some old := seen.lookup row.id then
        if old != row then throw .conflictingRecord
      else
        if seen.any (fun x => x.2.atTime = row.atTime) then throw .order
        seen := (row.id,row) :: seen
        dates := row.atTime :: dates
  let ordered := (dates.filter cut.includes).foldl (fun ts x => insertTime x ts) []
  let mut st : State Key Party := {}
  let mut h : History Key Party := {}
  for stamp in ordered do
    let action := (seen.find? (fun x => x.2.atTime = stamp)).map (fun x => x.2.event)
    st ← step st t stamp action
    h := ⟨(stamp,st) :: h.snapshots⟩
  return h

def File.atTime [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (time : Moment) :
    Except Issue (State Key Party) := do
  return (← f.history (.at time)).atCut (.at time)

end Obligations.SecurityPayment
