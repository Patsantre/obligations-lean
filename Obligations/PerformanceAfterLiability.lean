import Obligations.PenaltyRecovery
import Obligations.CoverDamages
import Obligations.PerformanceInKind

/-! Сарбаш, гл. 5, § 5, с. 273–275. Судьба требования о первоначальном
исполнении после денежного удовлетворения либо отказа кредитора. -/
namespace Obligations.Damages.PerformanceAfterLiability
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {Key Party Act : Type}

inductive Failure where | improper | total deriving DecidableEq
inductive Effect where | keep | release deriving DecidableEq
inductive Reason where | compensation | refusal | agreedSubstitute | contractEnded deriving DecidableEq
inductive Status where | retained | released (reason : Reason) deriving DecidableEq

inductive Issue (Key : Type) where
  | damages (why : Damages.Issue Key) | scope | chronology | incomplete
  | classification | terms | coverage | lossOfInterest | receiptOfNotice
  deriving DecidableEq

structure Target (Key : Type) where
  contract : Key
  duty : Key
  deriving DecidableEq

structure Special (Key : Type) where
  target : Target Key
  source : PenaltyRecovery.Basis Key
  onFullSatisfaction : Effect
  applies : Evidence

structure Refusal (Key Party : Type) where
  target : Target Key
  byParty : Party
  addressedTo : Party
  effective : Moment
  effectiveNotice : Evidence
  /-- Утрата интереса именно вследствие просрочки по этой обязанности. -/
  delayDefeatedPurpose : Evidence

structure Substitute (Key : Type) where
  target : Target Key
  agreed : Moment
  applicable : Evidence
  required : Nat
  positive : 0 < required
  /-- Идентификаторы проводок в счёт предусмотренного соглашением отступного. -/
  payments : List Key

structure Matter (Key Party Act : Type) where
  contract : Key
  principalDuty : Key
  performance : PerformanceInKind.Case Party Act
  breach : Breach Key Party
  failure : Failure
  /-- Квалификация относится к судьбе указанной основной обязанности.
  Может быть нарушена и отдельная обязанность по тому же договору. -/
  understood : Evidence
  /-- Выявлены все причитающиеся денежные требования за это нарушение
  в объёме, достаточном по применимой норме для замены исполнения. -/
  coversPerformance : Evidence
  file : File Key Party
  sanction : PenaltyRecovery.Accrual Key Party
  lossRule : Option (PenaltyRecovery.Terms Key Party) := none
  lossChoices : Option (PenaltyRecovery.Choices Key Party) := none
  special : Option (Special Key) := none
  refusal : Option (Refusal Key Party) := none
  substitute : Option (Substitute Key) := none
  ending : Option (Cover.Ending Key Party) := none
  /-- Дата, к которой прямо отнесён вывод о достаточности состава потерь.
  По умолчанию вывод охватывает состав потерь на дату его установления. -/
  coverageFrom : Option Moment := none

private def established (e : Evidence) (asOf : Moment) (missing : Issue Key) : Except (Issue Key) Bool :=
  (e.atTime asOf).elim (.error missing) pure

private def Matter.target (m : Matter Key Party Act) : Target Key := ⟨m.contract,m.principalDuty⟩

def Refusal.proven (n : Refusal Key Party) (asOf : Moment) : Except (Issue Key) Bool := do
  if n.effectiveNotice.atTime asOf == some false || n.delayDefeatedPurpose.atTime asOf == some false then return false
  if let .decided true known := n.effectiveNotice then
    if known.before n.effective && !asOf.before known then throw .chronology
  let _ ← established n.effectiveNotice asOf .receiptOfNotice
  let _ ← established n.delayDefeatedPurpose asOf .lossOfInterest
  return true

private def Matter.byRefusal [DecidableEq Key] [DecidableEq Party] (m : Matter Key Party Act) (cut asOf : Moment) :
    Except (Issue Key) (Option Reason) := do
  let some n := m.refusal | return none
  let duty := m.performance.obligation.duty
  if n.target != m.target || n.byParty != duty.creditor || n.addressedTo != duty.debtor || cut.before n.effective then return none
  if n.effective.day ≤ m.performance.obligation.dueDay then return none
  if let .fulfilled event := m.performance.obligation.history then
    if event.day < n.effective.day then return none
  return if ← n.proven asOf then some .refusal else none

private def Matter.bySubstitute [DecidableEq Key] [DecidableEq Party] (m : Matter Key Party Act)
    (cut asOf : Moment) : Except (Issue Key) (Option Reason) := do
  let some s := m.substitute | return none
  if s.target != m.target || cut.before s.agreed then return none
  let through := if m.file.completeThrough.before cut then m.file.completeThrough else cut
  let rows ← (m.file.entries through asOf (· == .paidPenalty)).mapError Issue.damages
  let paid := rows.filter (fun row => s.payments.contains row.id && !row.when.before s.agreed)
  if sumCredits paid .paidPenalty < s.required then return none
  if ← established s.applicable asOf .terms then return some .agreedSubstitute
  return none

private def Matter.byEnding [DecidableEq Key] [DecidableEq Party] (m : Matter Key Party Act)
    (cut asOf : Moment) : Except (Issue Key) (Option Reason) := do
  let some e := m.ending | return none
  if e.ref != m.file.ref || e.ref.duty != m.principalDuty then throw .scope
  if e.known.before e.effective || e.effective.before e.ref.occurred then throw .chronology
  if cut.before e.effective then return none
  if asOf.before e.known then throw .terms
  return some .contractEnded

private def Matter.coverageStart (m : Matter Key Party Act) (known : Moment) : Moment :=
  let heads := m.file.heads.filter (fun h => h.attributable.atTime known != some false)
  let income := m.file.infringerIncome.filter (fun g => g.attributable.atTime known != some false)
  m.coverageFrom.getD <|
    (heads.map Head.arises ++ (income.map Gain.earned).toList).foldl
      (fun last t => if last.before t && !known.before t then t else last) m.file.ref.occurred

private def Matter.compensationAt [DecidableEq Key] [DecidableEq Party] (m : Matter Key Party Act)
    (cut asOf : Moment) : Except (Issue Key) (Option Reason) := do
  if !m.file.receipts.any (fun r => r.ref == m.file.ref && !cut.before r.when &&
      r.amount > 0 && r.credit != .paidInterest395) then return none
  let mut override := none
  if let some s := m.special then
    if s.target == m.target && (← established s.applies asOf .terms) then override := some s.onFullSatisfaction
  if override != some .keep && !(← established m.understood asOf .classification) then throw .classification
  if override.getD (if m.failure == .total then .release else .keep) == .keep then return none
  if m.failure == .total && m.file.ref.duty != m.principalDuty && override.isNone then throw .scope
  let rows ← (m.file.entries cut asOf (fun c => c != .paidInterest395)).mapError Issue.damages
  if !(rows.any (·.amount > 0)) then return none
  let choices := m.lossChoices.getD ⟨m.file.completeThrough,[]⟩
  let balances := fun (file : File Key Party) =>
    if file.penalty.isSome && m.sanction.usesFiledTerms m.lossRule choices then
      (file.award (some m.breach) cut asOf (fun _ n => n)).map (fun a =>
        PenaltyRecovery.Rights.payable (.ok a.penalty) (.ok a.damages)) |>.mapError Issue.damages
    else (PenaltyRecovery.assess file (some m.breach) m.sanction m.lossRule choices cut asOf).mapError Issue.damages
  let .payable fine loss ← balances m.file | return none
  if (← fine.mapError Issue.damages) > 0 || (← loss.mapError Issue.damages) > 0 then return none
  let .payable grossFine grossLoss ← balances {m.file with receipts := []} | return none
  if (← grossFine.mapError Issue.damages) + (← grossLoss.mapError Issue.damages) == 0 then return none
  let .decided sufficient known := m.coversPerformance | throw .coverage
  if asOf.before known then throw .coverage
  if !sufficient then return none
  let effective := m.coverageStart known
  if m.coverageFrom.any (fun t => t.before m.file.ref.occurred || known.before t) then throw .chronology
  return if cut.before effective then none else some .compensation

/-- Полное денежное удовлетворение прекращает обязанность в момент расчёта.
Проверяем платежи и изменения объёма требования по сведениям, доступным на asOf.
Новый убыток не отменяет состоявшегося освобождения. -/
def Matter.byCompensation [DecidableEq Key] [DecidableEq Party] (m : Matter Key Party Act)
    (cut asOf : Moment) : Except (Issue Key) (Option Reason) := do
  if asOf.before cut then throw .chronology
  let through := if m.file.completeThrough.before cut then m.file.completeThrough else cut
  let payments := m.file.receipts.filter (fun p => p.ref == m.file.ref && !through.before p.when &&
    p.amount > 0 && p.credit != .paidInterest395)
  let mut problem := none
  if !payments.isEmpty then
    let coverage := match m.coversPerformance with
      | .decided true known => [m.coverageStart known] | _ => []
    let dates := [through] ++ coverage ++ payments.map Receipt.when ++ m.file.heads.map Head.arises ++
      (m.file.infringerIncome.map Gain.earned).toList ++
      (m.lossChoices.toList.bind (·.history)).map (·.effective) ++
      ((m.file.limitTerms.bind (·.clause)).map (·.agreed)).toList ++
      m.file.creditorConduct.map (·.throughTime) ++ (m.file.penalty.map (·.accruedThrough)).toList ++
      (m.sanction.review.map (fun r => (⟨r.throughDay,0⟩ : Moment))).toList
    for date in dates.eraseDups do
      if through.before date then continue
      match m.compensationAt date asOf with
      | .ok (some why) =>
        -- Две несовместимые версии использованного платежа могут попасть
        -- на разные даты. Ранний срез не разрешает этот конфликт.
        if let some p := payments.find? (fun p => !date.before p.when && m.file.receipts.any (fun q =>
            q.ref == p.ref && q.id == p.id && !through.before q.when && q != p)) then
          throw (.damages (.conflictingEntry p.id))
        return some why
      | .ok none => pure ()
      | .error why => problem := problem.orElse fun _ => some why
  if through.before cut then throw .incomplete
  if let some why := problem then throw why
  return none

/-- Каждый самостоятельный подтверждённый способ освобождения достаточен.
Если один из них установлен, неясность другой версии этому не препятствует. -/
def Matter.status [DecidableEq Key] [DecidableEq Party] (m : Matter Key Party Act) (cut asOf : Moment) :
    Except (Issue Key) Status := do
  if asOf.before cut || m.performance.asOf != cut.day then throw .chronology
  let r := m.file.ref
  let duty := m.performance.obligation.duty
  if r != m.breach.ref || m.contract != r.contract || r.debtor != duty.debtor || r.creditor != duty.creditor then throw .scope
  if cut.before r.occurred then return .retained
  let grounds := [m.byEnding,m.byRefusal,m.bySubstitute,m.byCompensation]
  let mut unresolved := none
  for g in grounds do
    match g cut asOf with
    | .ok (some reason) => return .released reason
    | .ok none => pure ()
    | .error why => unresolved := unresolved.orElse fun _ => some why
  if let some why := unresolved then throw why
  return .retained

def Status.MayDemand (s : Status) (c : PerformanceInKind.Case Party Act) (who against : Party)
    (what : Content Act) : Prop := s = .retained ∧ c.MayDemandInKind who against what

def Matter.MayDemand [DecidableEq Key] [DecidableEq Party] (m : Matter Key Party Act)
    (cut asOf : Moment) (who against : Party) (what : Content Act) : Prop :=
  ∃ s, m.status cut asOf = .ok s ∧ s.MayDemand m.performance who against what

theorem releaseEndsOriginalClaim (why : Reason) (c : PerformanceInKind.Case Party Act)
    (who against : Party) (what : Content Act) : ¬ (Status.released why).MayDemand c who against what := by
  intro h
  cases h.1

end Obligations.Damages.PerformanceAfterLiability
