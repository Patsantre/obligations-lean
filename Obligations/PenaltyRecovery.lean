import Obligations.DamageSources

/-! Сарбаш, гл. 5, § 3, с. 263–265. Одно нарушение может затрагивать
два требования с разным предметом доказывания. -/
namespace Obligations.Damages.PenaltyRecovery
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {Key Party Act Action : Type}

inductive Kind where | offset | exclusive | cumulative | alternative deriving DecidableEq
inductive Remedy where | penalty | damages deriving DecidableEq

structure Election (Key Party : Type) (Action : Type := Remedy) where
  ref : Ref Key Party
  byParty : Party
  remedy : Action
  /-- Момент юридически действительного выбора по данному эпизоду. -/
  effective : Moment
  established : Evidence

inductive Basis (Key : Type) where | law (provision : Key) | agreement (clause : Key)

structure Terms (Key Party : Type) where
  ref : Ref Key Party
  basis : Basis Key
  kind : Kind
  /-- Установлено, что именно это положение изменяет соотношение требований
  для данного нарушения. -/
  applies : Evidence

structure Choices (Key Party : Type) (Action : Type := Remedy) where
  completeThrough : Moment
  history : List (Election Key Party Action) := []

def firstEffective (xs : List (Election Key Party Action)) :=
  xs.foldl (fun first e => match first with
    | none => some e
    | some prev => if e.effective.before prev.effective then some e else first) none

theorem laterDeclarationKeepsFirst (xs : List (Election Key Party Action)) (first next : Election Key Party Action)
    (chosen : firstEffective xs = some first) (later : next.effective.before first.effective = false) :
    firstEffective (xs ++ [next]) = some first := by
  unfold firstEffective at chosen ⊢
  simp [List.foldl_append,chosen,later]

/-- В журнале подтверждённых заявлений проверяются все меры с первой
отметкой, а среди неподтверждённых — те, которые могли изменить выбор. -/
def resolveChoices [DecidableEq Action] (confirmed possible : List (Election Key Party Action)) :
    Except (Issue Key) (Option Action) :=
  match firstEffective confirmed with
  | none => if possible.isEmpty then .ok none else .error .electionEvidence
  | some first =>
    if confirmed.any (fun e => e.effective == first.effective && e.remedy != first.remedy) then .error .conflictingElections
    else if possible.any (fun e => !first.effective.before e.effective && e.remedy != first.remedy) then .error .electionEvidence
    else .ok (some first.remedy)

def Election.invalidChronology (known : Moment) (e : Election Key Party Action) :=
  match e.established with
  | .decided true atDay => atDay.before e.effective && !known.before atDay
  | _ => false

/-- Выбор фиксируется первым действительным волеизъявлением кредитора.
Если две несовместимые записи имеют одну отметку, требуется их порядок. -/
def Choices.atTime [DecidableEq Key] [DecidableEq Party] [DecidableEq Action] (c : Choices Key Party Action) (r : Ref Key Party)
    (cut asOf : Moment) : Except (Issue Key) (Option Action) := do
  if asOf.before cut then throw .chronology
  if c.completeThrough.before cut then throw .incomplete
  let eligible := c.history.filter (fun e => e.ref == r && e.byParty == r.creditor &&
    !e.effective.before r.occurred && !cut.before e.effective)
  if eligible.any (Election.invalidChronology asOf) then throw .chronology
  return ← resolveChoices (eligible.filter fun e => e.established.atTime asOf == some true)
    (eligible.filter fun e => (e.established.atTime asOf).isNone)

structure Review where
  /-- Период, к которому относятся выводы суда по ст. 404 и 333. -/
  throughDay : Nat
  known : Moment
  findings : Penalty.Findings
  contribution : Option Penalty.Contribution404 := none
  award333 : Option Nat := none
  legalFloor : Nat := 0
  minimumUnit : Penalty.MinimumUnitReading := .bookGap

structure Accrual (Key Party : Type) where
  ref : Ref Key Party
  currency : Key
  incident : Penalty.Incident Key Party
  law : Option Penalty.Statutory := none
  clause : Option (Penalty.Clause Key) := none
  /-- Срез на конец последнего дня при исчислении дневной пени.
  Юридически учитываемые дни и базы задаёт история нарушения. -/
  throughDay : Nat
  rounding : CurrencyClause.Rounding := .exact
  review : Option Review := none
  /-- База денежной санкции с учётом препятствий на день оценки. -/
  adjustBase : Option (Nat → Moment → Nat → Except (Issue Key) Nat) := none

def Accrual.selected [DecidableEq Key] [DecidableEq Party] (a : Accrual Key Party)
    (f : File Key Party) : Except (Issue Key) (Option Penalty.Selected) := do
  let i := a.incident
  let r := a.ref
  if r != f.ref || a.currency != f.market.currency || i.debtId != r.duty || i.debtor != r.debtor ||
      i.creditor != r.creditor then throw .scope
  if a.throughDay < r.occurred.day then return none
  if (i.breachOn r.occurred.day).isNone then throw .scope
  (Penalty.select i.debtId i.basis a.law a.clause).mapError (fun _ => Issue.penaltyEvidence)

private def Accrual.decision [DecidableEq Key] [DecidableEq Party] (a : Accrual Key Party)
    (file : File Key Party) (tariff : Penalty.Selected) (cut asOf : Moment) :
    Except (Issue Key) Penalty.Decision := do
  let last := min a.throughDay cut.day
  let period : Penalty.Period := ⟨a.ref.occurred.day,some last⟩
  let incident ← match a.adjustBase with
    | none => pure a.incident
    | some adjust => a.incident.adjustMoneyBase period.firstDay last fun day opening status =>
      if status == .excused then pure 0 else adjust day asOf opening
  let n ← ((incident.assess tariff period last).amount a.rounding).mapError (fun _ => Issue.penaltyEvidence)
  let mut active := a.review
  if let some review := active then
    if review.known.day < review.throughDay then throw .chronology
    if last < review.throughDay && (asOf.before review.known || (review.award333.isNone && review.contribution.isNone)) then
      active := none
    else if last != review.throughDay || asOf.before review.known then throw .penaltyEvidence
  let mut contribution := active.bind (·.contribution)
  if let some r ← CreditorConduct.select file.creditorConduct a.ref .penalty cut then
    if r.throughTime.day != last then throw .penaltyEvidence
    if contribution.any (fun c => !c.established || c.remainingByCourt > n) then throw .penaltyEvidence
    let prior := contribution.elim n (·.remainingByCourt)
    let extra ← r.deduction a.ref a.currency cut asOf prior (n-prior)
    contribution := some ⟨true,prior-extra⟩
  let some review := active |
    let adjusted := contribution.elim n (·.remainingByCourt)
    return ⟨n,adjusted,adjusted⟩
  (Penalty.decideAmount ⟨tariff.origin,n⟩ contribution review.findings review.award333 review.legalFloor review.minimumUnit).mapError
    (fun | .minimumUnitUnresolved => Issue.minimumPenaltyUnitUnresolved | _ => Issue.penaltyEvidence)

/-- Обе суммы можно требовать в пределах их остатков. До альтернативного
выбора каждое значение показывает последствия соответствующего варианта. -/
inductive Rights (α : Type) where
  | payable (penalty damages : α)
  | alternatives (ifPenalty ifDamages : α)
  deriving DecidableEq

def Rights.map (f : α → β) : Rights α → Rights β
  | .payable p d => .payable (f p) (f d)
  | .alternatives p d => .alternatives (f p) (f d)

abbrev Balances (Key : Type) := Rights (Except (Issue Key) Nat)

def duties (r : Ref Key Party) (currency : Key) (pay : Key → Nat → Act) (b : Balances Key) :=
  b.map (fun amount => amount.map (Money.paymentDuty r.debtor r.creditor (pay currency)))

def grossDamages [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (eligible : Except (Issue Key) Bool) (rule : Penalty.DamagesRule) (amount : Except (Issue Key) Nat)
    (cut asOf : Moment) (otherCover : Except (Issue Key) Nat) (upTo : Option Nat := none) :
    Except (Issue Key) Nat := do
  if rule == .exclusive || rule == .choosePenalty then return 0
  if !(← eligible) || (f.boundedDamages 1 cut asOf).toOption == some 0 then return 0
  let receipts ← f.entries cut asOf (fun c => c matches .restored _)
  let gross := (← f.assessLoss receipts cut asOf).net
  let loss ← if gross == 0 then pure 0 else otherCover.map (gross - ·)
  let n ← if rule == .offset && loss > 0 then amount else pure 0
  let uncovered := (rule.split n loss).damages
  -- Для распределения платежа достаточно установить покрытие в пределах его суммы.
  f.boundedDamages (upTo.elim uncovered (min uncovered)) cut asOf

/-- Доказательства размера второго требования нужны только при зачтённом
платеже по нему, который способен уменьшить первое требование. -/
def balance [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (rule : Penalty.DamagesRule)
    (own other : Credit Key) (amount : Except (Issue Key) Nat)
    (otherUpTo : Nat → Except (Issue Key) Nat) (cut asOf : Moment) :
    Except (Issue Key) Nat := do
  let due ← amount
  if due == 0 then return 0
  let paid := sumCredits (← f.entries cut asOf (· == own)) own
  if due ≤ paid || rule != .offset then return due - paid
  let otherPaid := sumCredits (← f.entries cut asOf (· == other)) other
  if otherPaid == 0 then return due - paid
  return rule.remaining due paid (← otherUpTo otherPaid) otherPaid

structure Amounts (Key : Type) where
  interest : Except (Issue Key) Nat
  penalty : Except (Issue Key) Nat
  damages : Except (Issue Key) Nat

/-- Сначала платежи удовлетворяют указанное в них требование. Избыток по
ст. 395 и зачётным требованиям уменьшает общий остаток только один раз.
При нескольких остатках сначала погашаются убытки, затем зачётная пеня. -/
def settleAmounts [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (eligible : Except (Issue Key) Bool)
    (rule : Penalty.DamagesRule) (penalty interest : Except (Issue Key) Nat) (cut asOf : Moment)
    (withInterest : Bool) : Amounts Key := Id.run do
  let loss := fun cap => grossDamages f eligible rule penalty cut asOf interest cap
  let fine := if rule == .chooseLoss then .ok 0 else
    balance f rule .paidPenalty .paidDamages penalty (fun paid => loss (some paid)) cut asOf
  let damages := balance f rule .paidDamages .paidPenalty (loss none) (fun _ => penalty) cut asOf
  if !withInterest then return ⟨.ok 0,fine,damages⟩
  let paid := fun credit => (f.entries cut asOf (· == credit)).map (sumCredits · credit)
  let interestLeft := do
    let due ← interest
    if due == 0 then return 0
    let remaining := due - (← paid .paidInterest395)
    if remaining == 0 then return 0
    let paidPenalty ← if rule == .offset then paid .paidPenalty else pure 0
    let credited := (← paid .paidDamages) + paidPenalty
    if credited == 0 then return remaining
    if rule == .offset && penalty.toOption.any (credited ≤ ·) then return remaining
    let uncovered ← loss (some credited)
    if credited ≤ uncovered then return remaining
    let sanction ← if rule == .offset then penalty else pure 0
    return remaining - (credited - uncovered - sanction)
  -- Верхняя граница нужна только для исключения заведомо нулевого избытка.
  -- Любая сумма, фактически зачтённая в другой остаток, проверяется через entries.
  let interestExcess := do
    let rows := f.receipts.filter (fun r => r.ref == f.ref && !cut.before r.when)
    let upper := sumCredits rows .paidInterest395
    if upper == 0 then return 0
    let due ← interest
    if upper ≤ due then return 0
    return (← paid .paidInterest395) - due
  let applyExcess := fun (due prior : Except (Issue Key) Nat) => do
    let n ← due
    if n == 0 then return 0
    let excess ← interestExcess
    if excess == 0 then return n
    return n - (excess - (← prior))
  return ⟨interestLeft, if rule == .offset then applyExcess fine damages else fine,
    applyExcess damages (.ok 0)⟩

/-- Ограничение относится к части убытков сверх присуждённой неустойки. -/
theorem offset_settlement_bounded [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (cut known : Moment) (sanction : Nat) (loss : Loss)
    (restored penaltyRows damageRows : List (Receipt Key Party))
    (ceiling : Option Nat)
    (bounded : ∀ n, f.boundedDamages n cut known = .ok (ceiling.elim n (min n)))
    (r : f.entries cut known (fun c => c matches .restored _) = .ok restored)
    (p : f.entries cut known (· == .paidPenalty) = .ok penaltyRows)
    (d : f.entries cut known (· == .paidDamages) = .ok damageRows)
    (assessed : f.assessLoss restored cut known = .ok loss) :
    let paidP := sumCredits penaltyRows .paidPenalty
    let paidD := sumCredits damageRows .paidDamages
    let extra := ceiling.elim (loss.net - sanction) (min (loss.net - sanction))
    let result := settleAmounts f (.ok true) .offset (.ok sanction) (.ok 0) cut known false
    result.penalty = .ok (sanction-paidP-(paidD-extra)) ∧
      result.damages = .ok (extra-paidD-(paidP-sanction)) := by
  let extra := ceiling.elim (loss.net-sanction) (min (loss.net-sanction))
  have gross (paid : Option Nat) : grossDamages f (.ok true) .offset (.ok sanction) cut known (.ok 0) paid =
      .ok (paid.elim extra (min extra)) := by
    cases ceiling with
    | none =>
      by_cases zero : loss.net = 0
      · simp [grossDamages,bounded,r,assessed,extra,zero,pure,Except.pure,bind,Except.bind,Except.map,Except.toOption,Option.elim]
      · have positive := Nat.pos_of_ne_zero zero
        simp [grossDamages,bounded,r,assessed,extra,zero,positive,pure,Except.pure,bind,Except.bind,Except.map,Except.toOption,Option.elim]
    | some cap =>
      cases cap with
      | zero => cases paid <;> simp [grossDamages,bounded,extra,Option.elim,Except.toOption,pure,Except.pure,bind,Except.bind]
      | succ k =>
        have one : min 1 (k+1) = 1 := by omega
        by_cases zero : loss.net = 0 <;> cases paid <;>
          simp [grossDamages,bounded,r,assessed,extra,zero,Option.elim,Except.toOption,pure,Except.pure,bind,Except.bind,Except.map,
            Nat.pos_of_ne_zero,one] <;> omega
  cases ceiling <;> simp [settleAmounts,Id.run,balance,gross,p,d,bind,Except.bind,pure,Except.pure,
    Penalty.DamagesRule.remaining,extra,Option.elim,
    show (Penalty.DamagesRule.offset == .chooseLoss) = false by decide]
  all_goals constructor <;> repeat' first | split | apply congrArg Except.ok | rfl | omega

/-- Для расчёта достаточно знать действие предела на суммы до доказанных потерь. -/
theorem offset_settlement_within [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (cut known : Moment) (sanction : Nat) (loss : Loss)
    (restored penaltyRows damageRows : List (Receipt Key Party)) (cap : Nat)
    (bounded : ∀ n ≤ loss.net, f.boundedDamages n cut known = .ok (min n cap))
    (r : f.entries cut known (fun c => c matches .restored _) = .ok restored)
    (p : f.entries cut known (· == .paidPenalty) = .ok penaltyRows)
    (d : f.entries cut known (· == .paidDamages) = .ok damageRows)
    (assessed : f.assessLoss restored cut known = .ok loss) :
    let extra := min (loss.net - sanction) cap
    let paidP := sumCredits penaltyRows .paidPenalty
    let paidD := sumCredits damageRows .paidDamages
    let result := settleAmounts f (.ok true) .offset (.ok sanction) (.ok 0) cut known false
    result.penalty = .ok (sanction-paidP-(paidD-extra)) ∧
      result.damages = .ok (extra-paidD-(paidP-sanction)) := by
  let extra := min (loss.net-sanction) cap
  have gross (paid : Option Nat) : grossDamages f (.ok true) .offset (.ok sanction) cut known (.ok 0) paid =
      .ok (paid.elim extra (min extra)) := by
    by_cases zero : loss.net = 0
    · have h := bounded 0 (Nat.zero_le _)
      cases paid <;> simp [grossDamages,extra,r,assessed,zero,h,Option.elim,pure,Except.pure,bind,Except.bind]
      all_goals split <;> rfl
    · have positive := Nat.pos_of_ne_zero zero
      have one := bounded 1 (by omega)
      have all := bounded (loss.net-sanction) (Nat.sub_le ..)
      cases paid with
      | none =>
        cases cap <;> simp [grossDamages,extra,r,assessed,one,all,zero,positive,Option.elim,
          pure,Except.pure,bind,Except.bind,Except.toOption,Except.map] <;> omega
      | some payment =>
        have part := bounded (min (loss.net-sanction) payment) (by omega)
        cases cap <;> simp [grossDamages,extra,r,assessed,one,part,zero,positive,Option.elim,
          pure,Except.pure,bind,Except.bind,Except.toOption,Except.map] <;> split <;> first | contradiction | omega | apply congrArg Except.ok; omega
  simp [settleAmounts,Id.run,balance,gross,p,d,bind,Except.bind,pure,Except.pure,
    Penalty.DamagesRule.remaining,extra,Option.elim,
    show (Penalty.DamagesRule.offset == .chooseLoss) = false by decide]
  constructor <;> repeat' first | split | apply congrArg Except.ok | rfl | omega

/-- Остатки зачётных требований за один эпизод по установленной санкции
и оценённым убыткам при полном возмещении. Суммы зачтённых платежей
берутся из тех же проверенных выписок, что и при раздельном предъявлении. -/
theorem offset_settlement [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (cut known : Moment) (sanction : Nat) (loss : Loss)
    (restored penaltyRows damageRows : List (Receipt Key Party))
    (full : f.limit = .full) (terms : f.limitTerms = none)
    (r : f.entries cut known (fun c => c matches .restored _) = .ok restored)
    (p : f.entries cut known (· == .paidPenalty) = .ok penaltyRows)
    (d : f.entries cut known (· == .paidDamages) = .ok damageRows)
    (assessed : f.assessLoss restored cut known = .ok loss) :
    let paidP := sumCredits penaltyRows .paidPenalty
    let paidD := sumCredits damageRows .paidDamages
    let extra := loss.net - sanction
    let result := settleAmounts f (.ok true) .offset (.ok sanction) (.ok 0) cut known false
    result.penalty = .ok (sanction-paidP-(paidD-extra)) ∧
      result.damages = .ok (extra-paidD-(paidP-sanction)) := by
  exact offset_settlement_bounded f cut known sanction loss restored penaltyRows damageRows none
    (fun n => by simp [File.boundedDamages,terms,full,Limit.apply,pure,Except.pure,bind,Except.bind,Option.elim])
    r p d assessed

/-- Без договорной неустойки убытки и проценты ст. 395 имеют один
совокупный остаток. Грубая сумма квитанций может включать копии. -/
theorem interest_settlement [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (cut known : Moment) (interest : Nat) (loss : Loss)
    (restored interestRows damageRows : List (Receipt Key Party))
    (full : f.limit = .full) (terms : f.limitTerms = none)
    (r : f.entries cut known (fun c => c matches .restored _) = .ok restored)
    (i : f.entries cut known (· == .paidInterest395) = .ok interestRows)
    (d : f.entries cut known (· == .paidDamages) = .ok damageRows)
    (upper : sumCredits interestRows .paidInterest395 ≤
      sumCredits (f.receipts.filter (fun row => row.ref == f.ref && !cut.before row.when)) .paidInterest395)
    (assessed : f.assessLoss restored cut known = .ok loss) :
    let paidI := sumCredits interestRows .paidInterest395
    let paidD := sumCredits damageRows .paidDamages
    let extra := loss.net - interest
    let result := settleAmounts f (.ok true) .chooseLoss (.ok 0) (.ok interest) cut known true
    result.interest = .ok (interest-paidI-(paidD-extra)) ∧
      result.damages = .ok (extra-paidD-(paidI-interest)) := by
  let extra := loss.net-interest
  have bounded (n : Nat) : f.boundedDamages n cut known = .ok n := by
    simp [File.boundedDamages,terms,full,Limit.apply,pure,Except.pure,bind,Except.bind]
  have gross (cap : Option Nat) : grossDamages f (.ok true) .chooseLoss (.ok 0) cut known (.ok interest) cap =
      .ok (cap.elim extra (min extra)) := by
    by_cases zero : loss.net = 0 <;>
      simp [grossDamages,bounded,r,assessed,extra,zero,pure,Except.pure,bind,Except.bind,Except.map,Except.toOption]
  have subtract (n paid : Nat) :
      (if n = 0 then Except.ok 0 else Except.ok (n-paid) : Except (Issue Key) Nat) = .ok (n-paid) := by
    split <;> simp_all
  have excess (raw paid : Nat) (bound : paid ≤ raw) :
      (if raw = 0 then Except.ok 0 else if raw ≤ interest then Except.ok 0 else Except.ok (paid-interest) :
        Except (Issue Key) Nat) = .ok (paid-interest) := by
    split <;> first | split <;> apply congrArg Except.ok <;> omega | apply congrArg Except.ok <;> omega
  simp [settleAmounts,Id.run,balance,gross,i,d,bind,Except.bind,pure,Except.pure,Except.map,
    Penalty.DamagesRule.remaining,extra,Option.elim,subtract,excess _ _ upper,
    show (Penalty.DamagesRule.chooseLoss == .offset) = false by decide]
  constructor <;> repeat' first | split | apply congrArg Except.ok | rfl | omega

private structure Report (Key : Type) where
  /-- До выбора альтернативной меры суммы относятся к двум разным вариантам. -/
  rule : Option Penalty.DamagesRule
  sums : Amounts Key

private def report [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (kind : Kind)
    (choices : Choices Key Party) (amount : Except (Issue Key) Nat) (cut asOf : Moment)
    (otherCover : Except (Issue Key) Nat) (damageEligible : Except (Issue Key) Bool) (withInterest : Bool) :
    Except (Issue Key) (Report Key) := do
  let sums := fun rule => settleAmounts f damageEligible rule amount otherCover cut asOf withInterest
  let payable := fun rule => Report.mk (some rule) (sums rule)
  match kind with
  | .offset => return payable .offset
  | .cumulative => return payable .cumulative
  | .exclusive => return payable .exclusive
  | .alternative =>
    let chosen ← choices.atTime f.ref cut asOf
    -- Зачтённое погашение альтернативной меры должно согласовываться
    -- с доказанным выбором. Одностороннего назначения платежа для выбора мало.
    let checkPaid := fun (branch : Remedy) => do
      let credit : Credit Key := if branch == .penalty then .paidPenalty else .paidDamages
      let receipts ← f.entries cut asOf (· == credit)
      if sumCredits receipts credit > 0 then throw (Issue.incompatibleCredit (Key := Key))
    match chosen with
    | some .penalty => checkPaid .damages; return payable .choosePenalty
    | some .damages => checkPaid .penalty; return payable .chooseLoss
    | none =>
      checkPaid .damages
      checkPaid .penalty
      let loss := sums .chooseLoss
      return ⟨none,⟨loss.interest,(sums .choosePenalty).penalty,loss.damages⟩⟩

/-- Для подтверждённого нарушения санкция выводится из условия или закона.
Отсутствие действительной неустойки оставляет обычное требование об убытках. -/
private def assessReport [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (b : Option (Breach Key Party))
    (a : Accrual Key Party) (terms : Option (Terms Key Party)) (choices : Choices Key Party) (cut asOf : Moment)
    (otherCover : Except (Issue Key) Nat) (withInterest := true) :
    Except (Issue Key) (Report Key) := do
  if !(← f.actionable b cut asOf (forPeriodPenalty := true)) then return ⟨some .chooseLoss,⟨.ok 0,.ok 0,.ok 0⟩⟩
  let damageEligible := f.actionable b cut asOf
  let selected ← a.selected f
  let some tariff := selected | do
    if f.penalty.isSome then throw .scope
    let s := settleAmounts f damageEligible .chooseLoss (.ok 0) otherCover cut asOf withInterest
    return ⟨some .chooseLoss,s⟩
  let mut kind := Kind.offset
  if let some term := terms then
    if term.ref != f.ref then throw .scope
    let some applies := term.applies.atTime asOf | throw .penaltyEvidence
    if applies then kind := term.kind
  let decision := a.decision f tariff cut asOf
  if let some prev := f.penalty then
    -- При наличии уже установленной санкции новая оценка должна описывать
    -- тот же период и основание. Расхождение требует согласования сведений.
    if prev.ref != f.ref || prev.currency != a.currency then throw .penaltyEvidence
    prev.checkPeriod cut asOf
    if prev.accruedThrough.day != min a.throughDay cut.day then throw .penaltyEvidence
    if (← decision) != prev.decision then throw .penaltyEvidence
    let priorKind := match prev.rule with
      | .offset => Kind.offset | .exclusive => .exclusive | .cumulative => .cumulative | _ => .alternative
    if priorKind != kind then throw .scope
    if kind == .alternative then
      let choice ← choices.atTime f.ref cut asOf
      if choice != some (if prev.rule == .choosePenalty then .penalty else .damages) then throw .electionEvidence
  report f kind choices (decision.map (·.awarded)) cut asOf otherCover damageEligible withInterest

def assessWithInterest [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (b : Option (Breach Key Party))
    (a : Accrual Key Party) (terms : Option (Terms Key Party)) (choices : Choices Key Party) (cut asOf : Moment)
    (otherCover : Except (Issue Key) Nat) (withInterest := true) :
    Except (Issue Key) (Except (Issue Key) Nat × Balances Key) := do
  let r ← assessReport f b a terms choices cut asOf otherCover withInterest
  let rights := if r.rule.isSome then Rights.payable else Rights.alternatives
  return (r.sums.interest,rights r.sums.penalty r.sums.damages)

def Accrual.usesFiledTerms (a : Accrual Key Party) (terms : Option (Terms Key Party)) (choices : Choices Key Party) :=
  a.law.isNone && a.clause.isNone && a.review.isNone && a.adjustBase.isNone && terms.isNone && choices.history.isEmpty

/-- Денежные обязанности по уже выбранной мере и фактически оценённые потери.
При исключительной неустойке оценка размера убытков не требуется. -/
def award [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (b : Breach Key Party)
    (a : Accrual Key Party) (terms : Option (Terms Key Party)) (choices : Choices Key Party)
    (cut asOf : Moment) (pay : Key → Nat → Act) : Except (Issue Key) (Award Party Act) := do
  -- В прежних делах санкция могла быть задана только готовым судебным расчётом.
  if a.usesFiledTerms terms choices then
    return ← f.award (some b) cut asOf pay
  let r ← assessReport f (some b) a terms choices cut asOf (.ok 0) false
  let some rule := r.rule | throw .electionEvidence
  let penalty ← r.sums.penalty
  let damages ← r.sums.damages
  let duty := Money.paymentDuty f.ref.debtor f.ref.creditor (pay f.market.currency)
  let base : Award Party Act := {penalty,damages,penaltyDuty := duty penalty,damagesDuty := duty damages}
  if rule == .exclusive || rule == .choosePenalty then return base
  if !(← f.actionable (some b) cut asOf) || (f.boundedDamages 1 cut asOf).toOption == some 0 then return base
  let receipts ← f.entries cut asOf (fun c => c matches .restored _)
  let loss ← f.assessLoss receipts cut asOf
  return {base with actual := loss.actual,profit := loss.profit,restored := loss.restored,
                    furtherReduction404 := loss.furtherReduction404}

def assess [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (b : Option (Breach Key Party))
    (a : Accrual Key Party) (terms : Option (Terms Key Party)) (choices : Choices Key Party) (cut asOf : Moment)
    (otherCover : Except (Issue Key) Nat := .ok 0) : Except (Issue Key) (Balances Key) :=
  (assessWithInterest f b a terms choices cut asOf otherCover false).map Prod.snd

/-- При расчёте санкции по условиям дела успешное присуждение имеет
те же остатки неустойки и убытков, что и ведомость для проверки компенсации. -/
theorem assess_of_award [DecidableEq K] [DecidableEq P] (f : File K P) (b : Breach K P)
    (a : Accrual K P) (terms : Option (Terms K P)) (choices : Choices K P) (cut seen : Moment)
    (pay : K → Nat → A) (computed : a.usesFiledTerms terms choices = false)
    (issued : award f b a terms choices cut seen pay = .ok result) :
    assess f (some b) a terms choices cut seen = .ok (.payable (.ok result.penalty) (.ok result.damages)) := by
  cases reportEq : assessReport f (some b) a terms choices cut seen (.ok 0) false with
  | error err => simp [award,computed,reportEq,bind,Except.bind,pure,Except.pure] at issued
  | ok r =>
    cases ruleEq : r.rule with
    | none => simp [award,computed,reportEq,ruleEq,bind,Except.bind,throw,throwThe,MonadExceptOf.throw,pure,Except.pure] at issued
    | some rule =>
      cases fineEq : r.sums.penalty with
      | error err => simp [award,computed,reportEq,ruleEq,fineEq,bind,Except.bind,pure,Except.pure] at issued
      | ok fine =>
        cases lossEq : r.sums.damages with
        | error err => simp [award,computed,reportEq,ruleEq,fineEq,lossEq,bind,Except.bind,pure,Except.pure] at issued
        | ok loss =>
          simp [assess,assessWithInterest,reportEq,ruleEq,fineEq,lossEq,Except.map,pure,Except.pure,bind,Except.bind]
          simp only [award,computed,reportEq,ruleEq,fineEq,lossEq,Bool.false_eq_true,if_false,bind,Except.bind,
            pure,Except.pure] at issued
          repeat' first | split at issued | contradiction | cases issued; exact ⟨rfl,rfl⟩

/-- Расчёт убытков после применения предела ответственности, когда проверка условий
не обнаружила неустойки и в деле нет отдельного решения о ней. -/
theorem assess_loss_only_bounded [DecidableEq K] [DecidableEq P] (f : File K P) (b : Breach K P)
    (a : Accrual K P) (terms : Option (Terms K P)) (choices : Choices K P) (cut seen : Moment)
    (noAward : f.penalty = none) (noTariff : a.selected f = .ok none)
    (period : f.actionable (some b) cut seen true = .ok true)
    (eligible : f.actionable (some b) cut seen = .ok true)
    (restored : f.entries cut seen (fun c => c matches .restored _) = .ok restorationRows)
    (paid : f.entries cut seen (· == .paidDamages) = .ok paymentRows)
    (valued : f.assessLoss restorationRows cut seen = .ok loss)
    (bounded : f.boundedDamages loss.net cut seen = .ok capped)
    (zeroCap : f.boundedDamages 1 cut seen = .ok 0 → capped = 0) :
    assess f (some b) a terms choices cut seen =
      .ok (.payable (.ok 0) (.ok (capped - sumCredits paymentRows .paidDamages))) := by
  have gross : grossDamages f (.ok true) .chooseLoss (.ok 0) cut seen (.ok 0) none = .ok capped := by
    cases probe : f.boundedDamages 1 cut seen with
    | error err =>
      by_cases zero : loss.net = 0 <;>
        simpa [grossDamages,probe,restored,valued,zero,pure,Except.pure,bind,Except.bind,Except.map,Except.toOption,Option.elim] using bounded
    | ok n =>
      cases n with
      | zero => simp [grossDamages,probe,zeroCap probe,pure,Except.pure,bind,Except.bind,Except.toOption]
      | succ n =>
        by_cases zero : loss.net = 0 <;>
          simpa [grossDamages,probe,restored,valued,zero,pure,Except.pure,bind,Except.bind,Except.map,Except.toOption,Option.elim] using bounded
  by_cases zero : capped = 0 <;>
    simp [assess,assessWithInterest,assessReport,period,eligible,noAward,noTariff,settleAmounts,
      gross,balance,zero,paid,Id.run,pure,Except.pure,bind,Except.bind,Except.map]

/-- Расчёт необременённых лимитом убытков, когда проверка условий
не обнаружила неустойки и в деле нет отдельного решения о ней. -/
theorem assess_loss_only [DecidableEq K] [DecidableEq P] (f : File K P) (b : Breach K P)
    (a : Accrual K P) (terms : Option (Terms K P)) (choices : Choices K P) (cut seen : Moment)
    (noAward : f.penalty = none) (noTariff : a.selected f = .ok none)
    (period : f.actionable (some b) cut seen true = .ok true)
    (eligible : f.actionable (some b) cut seen = .ok true)
    (full : f.limit = .full) (noLimit : f.limitTerms = none)
    (restored : f.entries cut seen (fun c => c matches .restored _) = .ok restorationRows)
    (paid : f.entries cut seen (· == .paidDamages) = .ok paymentRows)
    (valued : f.assessLoss restorationRows cut seen = .ok loss) :
    assess f (some b) a terms choices cut seen =
      .ok (.payable (.ok 0) (.ok (loss.net - sumCredits paymentRows .paidDamages))) := by
  have bounded (n : Nat) : f.boundedDamages n cut seen = .ok n := by
    simp [File.boundedDamages,full,noLimit,Limit.apply,pure,Except.pure,bind,Except.bind]
  exact assess_loss_only_bounded f b a terms choices cut seen noAward noTariff period eligible restored paid
    valued (bounded _) (by simp [bounded])

end Obligations.Damages.PenaltyRecovery
