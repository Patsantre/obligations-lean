import Obligations.SuretyDefences
import Obligations.PenaltyJudgment
import Obligations.SolidaryRecourse

/-! Глава 3, §§ 6–8. Требование первоначального кредитора на одну дату.
Идентификаторы долгов и поручительств однозначны в пределах журнала.
Суммы выражены в одной минимальной денежной единице. -/
namespace Obligations.Surety
open Security
variable {Id Party : Type}

inductive Formation where
  | notAgreed | oralAgreement | writtenAgreement | writtenOfferAccepted
  | byLaw (factsEstablished : Bool)
  deriving DecidableEq

inductive Scope (Id : Type) where
  | specified (debt : Id)
  | undetermined
  | allExistingAndFuture

inductive Route where | solidary | subsidiary | agreedOrder deriving DecidableEq
inductive Reply where
  | notRequested | pending | refused | reasonableTimeExpired
  deriving DecidableEq

structure DemandFacts where
  reply : Reply := .notRequested
  /-- Часть того же требования, доступная через зачёт или бесспорное
  взыскание с должника; совпадающие суммы учтены однократно. -/
  directlyRecoverable : Nat := 0
  agreedConditionsMet : Bool := false

def Route.ready (r : Route) (f : DemandFacts) : Bool :=
  match r with
  | .solidary => true
  | .subsidiary => f.reply = .refused || f.reply = .reasonableTimeExpired
  | .agreedOrder => f.agreedConditionsMet

def Route.available (r : Route) (f : DemandFacts) (amount : Nat) : Nat :=
  if !r.ready f then 0
  else if r = .subsidiary then amount - f.directlyRecoverable else amount

inductive Component where
  | principal | interest | penalty | damages | courtCosts
  deriving DecidableEq

structure Terms (Id Party : Type) where
  id : Id
  debtor : Party
  creditor : Party
  surety : Party
  formation : Formation
  scope : Scope Id
  effectiveFrom : Nat
  activeOn : Nat → Bool := fun _ => true
  business : Bool := false
  citizen : Bool := false
  route : Route := .solidary
  covers : Component → Bool := fun _ => true
  /-- При наличии предела моделируется согласованная предельная сумма
  всех выплат по этому поручительству за весь период. -/
  totalPaymentLimit : Option Nat := none

inductive Issue where
  | noAgreement | invalidWriting | unidentifiedDebt | unsupportedBlanket
  | statutoryFactsMissing | partiesCoincide | duplicateDebt | valuationRequired
  deriving DecidableEq, Repr

def Terms.check [DecidableEq Party] (t : Terms Id Party) : Except Issue Unit := do
  if t.debtor = t.surety ∨ t.creditor = t.surety ∨ t.creditor = t.debtor then
    throw .partiesCoincide
  match t.formation with
  | .notAgreed => throw .noAgreement
  | .oralAgreement => throw .invalidWriting
  | .byLaw false => throw .statutoryFactsMissing
  | _ => pure ()
  match t.scope with
  | .undetermined => throw .unidentifiedDebt
  | .allExistingAndFuture =>
    if t.formation != .byLaw true && (!t.business || t.totalPaymentLimit.isNone) then
      throw .unsupportedBlanket
  | .specified _ => pure ()

/-- Поступление уже принято и зачтено в указанной сумме. Поле under
отличает выплаты по конкретному поручительству от исполнения иным лицом. -/
structure Receipt (Id : Type) where
  debt : Id
  day : Nat
  part : Component
  amount : Nat
  under : Option Id := none

def received [DecidableEq Id] (journal : List (Receipt Id)) (day : Nat)
    (select : Receipt Id → Bool) : Nat :=
  journal.foldl (fun total r => if r.day ≤ day && select r then total + r.amount else total) 0

structure Ancillary where
  interest : Nat := 0
  compensation : Penalty.Compensation := ⟨0, 0⟩
  damagesEstablished : Bool := true
  recoveryCosts : Nat := 0

structure Debt (Id Party : Type) where
  id : Id
  debtor : Party
  creditor : Party
  overduePrincipal : Nat
  charges : Ancillary := {}
  demand : DemandFacts := {}

def postedInstallments [DecidableEq Id] (a : Installments Id Party) (journal : List (Receipt Id)) :
    Installments Id Party :=
  let extraPrincipal := journal.filterMap fun r =>
    if r.debt = a.id && r.part = .principal then some ⟨r.day, r.amount⟩ else none
  {a with payments := a.payments ++ extraPrincipal}

/-- Срез на конец дня. Основной долг из прежнего графика уже включает
платежи из payments. В дополнительном журнале находятся только новые,
не включённые туда поступления. Возвраты в текущий день уменьшают
просрочку. Новый взнос со сроком сегодня ещё не просрочен. -/
def loanDebt [DecidableEq Id] (a : Installments Id Party) (status : LoanStatus)
    (cal : PerformanceTerm.Calendar) (day : Nat) (journal : List (Receipt Id))
    (extras : Ancillary := {}) (demand : DemandFacts := {}) : Debt Id Party :=
  let posted := postedInstallments a journal
  let overdue := match day with
    | 0 => 0
    | d + 1 =>
      let prior := loanPosition posted status cal d
      let current := loanPosition posted status cal (d+1)
      let paymentsToday := totalBy posted.payments (d+1) - totalBy posted.payments d
      min current.due (prior.due - paymentsToday)
  ⟨a.id, a.debtor, a.creditor, overdue, extras, demand⟩

/-- В ручном срезе основной долг уже очищен от поступлений, как в loanDebt.
Остальные составляющие — причитающиеся в связи с установленным нарушением
суммы до вычета поступлений из журнала. Издержки относятся ко взысканию
долга с основного должника. -/
def Debt.covered [DecidableEq Id] (d : Debt Id Party) (covers : Component → Bool)
    (day : Nat) (journal : List (Receipt Id)) : Except Issue Nat := do
  if covers .damages && !d.charges.damagesEstablished then throw .valuationRequired
  let net := fun part gross => if covers part then
      gross - received journal day (fun r => r.debt = d.id && r.part = part) else 0
  return (if covers .principal then d.overduePrincipal else 0) +
    net .interest d.charges.interest + net .penalty d.charges.compensation.penalty +
    net .damages d.charges.compensation.damages + net .courtCosts d.charges.recoveryCosts

structure Collateral where
  netSaleProceeds : Nat
  /-- Приоритетные суммы, включая при необходимости непогашенную часть
  требования первоначального кредитора. Выручка уже очищена от расходов. -/
  aheadOfSurety : Nat := 0

def Collateral.recoverable (c : Collateral) (paid : Nat) : Nat :=
  min paid (c.netSaleProceeds - c.aheadOfSurety)

structure Impairment where
  original : Collateral
  current : Collateral
  existedAtFormation : Bool
  attributableToCreditor : Bool
  reasonableRelianceProved : Bool
  /-- Здесь из изменяющих правило соглашений реализован только полный
  отказ от освобождения при утрате обеспечения. -/
  agreedWaiver : Bool := false

def Impairment.release (e : Impairment) (citizen : Bool) (exposure : Nat) : Nat :=
  if e.existedAtFormation && e.attributableToCreditor && e.reasonableRelianceProved &&
      (citizen || !e.agreedWaiver)
  then e.original.recoverable exposure - e.current.recoverable exposure else 0

theorem releaseWithinExposure (e : Impairment) (citizen : Bool) (amount : Nat) :
    e.release citizen amount ≤ amount := by
  unfold Impairment.release Collateral.recoverable
  split <;> omega

private def bounded (limit : Option Nat) (amount : Nat) : Nat := limit.elim amount (min amount)

/-- Право поручителя приостановить уплату цены выводится из того же обмена
и журнала поставки, что в главе 2. Уже заявленное возражение оцениваем на
дату решения. Рассматривается состоявшаяся просрочка встречной поставки. -/
def saleDispute (sale : ReciprocalPerformance.Exchange Party Act) (key : Id)
    (terms : ReciprocalPerformance.Terms) (journal : ReciprocalPerformance.Journal)
    (day : Nat) (pleaded : Bool) :
    Except ReciprocalPerformance.Issue (Debt Id Party × Hearing Id Party) := do
  let due ← ((terms.deadline .customer).period sale journal .customer terms.calendar day).mapError
    ReciprocalPerformance.Issue.deadlineCondition
  let overdue := match due with
    | .determined window => if window.last < day then ReciprocalPerformance.remaining sale journal .customer day else 0
    | _ => 0
  let suspended ← if pleaded then do
    let p ← ReciprocalPerformance.protection sale terms journal .customer .suspend none day (some overdue)
    pure p.qty
    else pure 0
  -- При обычной отделимой поставке суд учитывает и п. 3 ст. 328.
  -- Тот же недопоставленный товар нельзя вычесть из цены дважды.
  if terms.relation != .exchange then throw .creditorDelayRules
  let valueDelivered := sale.value .provider (ReciprocalPerformance.supplied sale journal .provider day)
  let priceReceived := ReciprocalPerformance.supplied sale journal .customer day
  let courtBar := if terms.courtWithoutOwnPerformance .provider then 0
    else overdue - (valueDelivered - priceReceived)
  return (⟨key, sale.customer, sale.provider, overdue, {}, {}⟩,
    {secured := key, suspendedPrice := max suspended courtBar})

private def disputedAmount [DecidableEq Id] [DecidableEq Party] (t : Terms Id Party)
    (d : Debt Id Party) (day : Nat) (journal : List (Receipt Id)) (h : Pleas Id Party) :
    Except Issue Nat := do
  if h.barsSuit then return 0
  let adjusted := {d with overduePrincipal := d.overduePrincipal - h.suspendedPrice}
  let gross ← adjusted.covered t.covers day journal
  return h.recoverable d.debtor d.creditor day (t.route == .subsidiary) d.demand.directlyRecoverable gross
    (fun other => received journal day (fun r => r.debt = other && r.part = .principal))

def Terms.selects [DecidableEq Id] [DecidableEq Party] (t : Terms Id Party)
    (id : Id) (debtor creditor : Party) : Bool :=
  debtor = t.debtor && creditor = t.creditor && match t.scope with
    | .specified selected => decide (selected = id)
    | .allExistingAndFuture => true
    | .undetermined => false

private def Terms.availableTotal [DecidableEq Id] [DecidableEq Party] (t : Terms Id Party)
    (day : Nat) (debts : List (Debt Id Party)) (journal : List (Receipt Id))
    (loss : Option (Id × Impairment)) (hearing : Option (Pleas Id Party)) (limit : Option Nat) : Except Issue Nat := do
  t.check
  if day < t.effectiveFrom || !t.activeOn day || limit = some 0 then return 0
  let mut total := 0
  let mut seen : List Id := []
  for d in debts do
    if t.selects d.id d.debtor d.creditor then
      if seen.contains d.id then throw .duplicateDebt
      seen := d.id :: seen
      if t.route.ready d.demand then
        let applicable := hearing.filter (fun h => h.secured == d.id)
        let available ← disputedAmount t d day journal (applicable.getD {secured := d.id})
        let exposure := bounded limit available
        let released := match loss with
          | some (id, e) => if d.id = id then e.release t.citizen exposure else 0
          | none => 0
        total := total + (exposure - released)
  return total

def Terms.remainingLimit [DecidableEq Id] (t : Terms Id Party) (day : Nat) (journal : List (Receipt Id)) :=
  t.totalPaymentLimit.map (· - received journal day (fun r => r.under = some t.id))

/-- Один общий лимит для всех выбранных долгов. Утрата обеспечения
относится к одному указанному долгу и учитывается один раз. Для залога,
обеспечивающего сразу несколько долгов, нужна установленная разбивка. -/
def Terms.amount [DecidableEq Id] [DecidableEq Party] (t : Terms Id Party) (day : Nat)
    (debts : List (Debt Id Party)) (journal : List (Receipt Id))
    (loss : Option (Id × Impairment) := none) (hearing : Option (Hearing Id Party) := none) : Except Issue Nat :=
  let limit := t.remainingLimit day journal
  (t.availableTotal day debts journal loss (hearing.map Hearing.toPleas) limit).map (bounded limit)

theorem Terms.invalidAmount [DecidableEq Id] [DecidableEq Party] (t : Terms Id Party)
    (day : Nat) (debts : List (Debt Id Party)) (journal : List (Receipt Id))
    (loss : Option (Id × Impairment)) (hearing : Option (Hearing Id Party)) (why : Issue)
    (invalid : t.check = .error why) :
    t.amount day debts journal loss hearing = .error why := by
  simp [Terms.amount,Terms.availableTotal,invalid,bind,Except.bind,Except.map]

theorem withinAgreedLimitAtHearing [DecidableEq Id] [DecidableEq Party] (t : Terms Id Party)
    (day limit amount : Nat) (debts : List (Debt Id Party)) (journal : List (Receipt Id))
    (loss : Option (Id × Impairment)) (hearing : Option (Hearing Id Party)) (agreed : t.totalPaymentLimit = some limit)
    (assessed : t.amount day debts journal loss hearing = .ok amount) :
    amount ≤ limit - received journal day (fun r => r.under = some t.id) := by
  simp only [Terms.amount, Terms.remainingLimit, agreed, Option.map] at assessed
  generalize t.availableTotal day debts journal loss _ _ = result at assessed
  cases result with
  | error _ => contradiction
  | ok value =>
    injection assessed with eq
    subst amount
    exact Nat.min_le_right ..

theorem withinAgreedLimit [DecidableEq Id] [DecidableEq Party] (t : Terms Id Party)
    (day limit amount : Nat) (debts : List (Debt Id Party)) (journal : List (Receipt Id))
    (loss : Option (Id × Impairment)) (agreed : t.totalPaymentLimit = some limit)
    (assessed : t.amount day debts journal loss = .ok amount) :
    amount ≤ limit - received journal day (fun r => r.under = some t.id) :=
  withinAgreedLimitAtHearing t day limit amount debts journal loss none agreed assessed

theorem debtorCannotRemoveDefence [DecidableEq Id] [DecidableEq Party] (t : Terms Id Party)
    (day : Nat) (debts : List (Debt Id Party)) (journal : List (Receipt Id))
    (loss : Option (Id × Impairment)) (h : Hearing Id Party) (stance : DebtorPosition) (ban : Bool) :
    t.amount day debts journal loss (some {h with debtorPosition := stance, contractualBan := ban}) =
      t.amount day debts journal loss (some h) := by
  cases h
  rfl

def Terms.claim [DecidableEq Id] [DecidableEq Party] (t : Terms Id Party) (day : Nat)
    (debts : List (Debt Id Party)) (journal : List (Receipt Id)) (loss := none) (hearing := none) := do
  let amount ← t.amount day debts journal loss hearing
  return Money.paymentDuty t.surety t.creditor (fun x => x) amount

private theorem bounded_le (lim : Option Nat) (x : Nat) : bounded lim x ≤ x := by
  cases lim with
  | none => exact Nat.le_refl _
  | some _ => exact Nat.min_le_left _ _

private theorem dispute_le [DecidableEq Id] [DecidableEq Party] (t : Terms Id Party)
    (d : Debt Id Party) (day : Nat) (journal : List (Receipt Id)) (h : Pleas Id Party)
    (plain : d.charges = {}) :
    ∃ n, disputedAmount t d day journal h = .ok n ∧ n ≤ d.overduePrincipal := by
  have recovers (x : Nat) (f : Id → Nat) :
      h.recoverable d.debtor d.creditor day (t.route == .subsidiary) d.demand.directlyRecoverable x f ≤ x := by
    unfold Pleas.recoverable
    split <;> (try dsimp only) <;> split <;> first | exact Nat.sub_le .. | exact Nat.le_refl _ | split <;> omega
  by_cases bar : h.barsSuit = true
  · exact ⟨0,by simp [disputedAmount,bar,pure,Except.pure],Nat.zero_le _⟩
  simp [disputedAmount,bar,Debt.covered,plain,pure,Except.pure,bind,Except.bind]
  apply Nat.le_trans (recovers ..)
  split <;> omega

/-- Если передан только остаток основного долга, возражения, утрата
обеспечения и общий лимит не могут увеличить взыскание сверх остатка. -/
theorem principal_bound [DecidableEq Id] [DecidableEq Party] (t : Terms Id Party)
    (d : Debt Id Party) (day : Nat) (journal : List (Receipt Id))
    (loss : Option (Id × Impairment)) (hearing : Option (Hearing Id Party)) (n : Nat)
    (plain : d.charges = {}) (run : t.amount day [d] journal loss hearing = .ok n) :
    n ≤ d.overduePrincipal := by
  cases check : t.check with
  | error e => rw [t.invalidAmount _ _ _ _ _ _ check] at run; contradiction
  | ok u =>
    cases u
    let h := ((hearing.map Hearing.toPleas).filter (fun h => h.secured == d.id)).getD {secured := d.id}
    obtain ⟨x,yes,le⟩ := dispute_le t d day journal h plain
    simp only [Terms.amount,Terms.availableTotal,check,bind,Except.bind,pure,Except.pure] at run
    split at run
    · injection run with eq
      subst n
      exact Nat.le_trans (bounded_le ..) (Nat.zero_le _)
    · dsimp [h] at yes
      cases sel : t.selects d.id d.debtor d.creditor <;>
        cases ready : t.route.ready d.demand <;>
        simp [forIn,List.forIn,List.forIn.loop,bind,Except.bind,pure,Except.pure,
              sel,ready,yes,Except.map] at run <;> subst n
      all_goals apply Nat.le_trans (bounded_le ..)
      all_goals first | exact Nat.zero_le _ | exact Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (bounded_le ..) le)

end Obligations.Surety
