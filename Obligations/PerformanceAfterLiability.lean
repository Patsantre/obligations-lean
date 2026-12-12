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

/-- Расчёт двух денежных требований по одному эпизоду с указанной выпиской о платежах. -/
def Matter.compensationBalances [DecidableEq Key] [DecidableEq Party] (m : Matter Key Party Act)
    (file : File Key Party) (cut asOf : Moment) :
    Except (Issue Key) (PenaltyRecovery.Balances Key) := Id.run do
  let choices := m.lossChoices.getD ⟨m.file.completeThrough,[]⟩
  return if file.penalty.isSome && m.sanction.usesFiledTerms m.lossRule choices then
      (file.award (some m.breach) cut asOf (fun _ n => n)).map (fun a =>
        PenaltyRecovery.Rights.payable (.ok a.penalty) (.ok a.damages)) |>.mapError Issue.damages
    else (PenaltyRecovery.assess file (some m.breach) m.sanction m.lossRule choices cut asOf).mapError Issue.damages

/-- В денежное удовлетворение по правилам о судьбе первоначальной обязанности
входят восстановление потери, возмещение убытков и уплата договорной или законной неустойки. -/
def compensationCredit : Credit Key → Bool
  | .restored _ | .paidDamages | .paidPenalty => true
  | .paidInterest395 | .paidCourtAward _ => false

private def Matter.compensationAt [DecidableEq Key] [DecidableEq Party] (m : Matter Key Party Act)
    (cut asOf : Moment) : Except (Issue Key) (Option Reason) := do
  if !m.file.receipts.any (fun r => r.ref == m.file.ref && !cut.before r.when &&
      r.amount > 0 && compensationCredit r.credit) then return none
  let mut override := none
  if let some s := m.special then
    if s.target == m.target && (← established s.applies asOf .terms) then override := some s.onFullSatisfaction
  if override != some .keep && !(← established m.understood asOf .classification) then throw .classification
  if override.getD (if m.failure == .total then .release else .keep) == .keep then return none
  if m.failure == .total && m.file.ref.duty != m.principalDuty && override.isNone then throw .scope
  let rows ← (m.file.entries cut asOf compensationCredit).mapError Issue.damages
  if !(rows.any (·.amount > 0)) then return none
  let .payable fine loss ← m.compensationBalances m.file cut asOf | return none
  if (← fine.mapError Issue.damages) > 0 || (← loss.mapError Issue.damages) > 0 then return none
  let .payable grossFine grossLoss ← m.compensationBalances {m.file with receipts := []} cut asOf | return none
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
    p.amount > 0 && compensationCredit p.credit)
  let mut problem := none
  if !payments.isEmpty then
    let coverage := match m.coversPerformance with
      | .decided true known => [m.coverageStart known] | _ => []
    let dates := coverage ++ payments.map Receipt.when ++ m.file.heads.map Head.arises ++
      (m.file.infringerIncome.map Gain.earned).toList ++
      (m.lossChoices.toList.bind (·.history)).map (·.effective) ++
      ((m.file.limitTerms.bind (·.clause)).map (·.agreed)).toList ++
      m.file.creditorConduct.map (·.throughTime) ++ (m.file.penalty.map (·.accruedThrough)).toList ++
      (m.sanction.review.map (fun r => (⟨r.throughDay,0⟩ : Moment))).toList
    for date in through :: (dates.filter (· != through)).eraseDups do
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

private theorem improper_at [DecidableEq Key] [DecidableEq Party] (m : Matter Key Party Act)
    (date known : Moment) (ordinary : m.special = none) (improper : m.failure = .improper)
    (understood : m.understood.atTime known = some true) :
    m.compensationAt date known = .ok none := by
  simp [Matter.compensationAt,ordinary,improper,established,understood,Option.getD,bind,Except.bind,pure,Except.pure]

/-- При установленном ненадлежащем исполнении обычная денежная компенсация
сохраняет основную обязанность независимо от числа и дат проводок. -/
theorem Matter.improper_keeps [DecidableEq Key] [DecidableEq Party] (m : Matter Key Party Act)
    (cut known : Moment) (clock : known.before cut = false) (complete : m.file.completeThrough.before cut = false)
    (ordinary : m.special = none) (improper : m.failure = .improper)
    (understood : m.understood.atTime known = some true) : m.byCompensation cut known = .ok none := by
  have self : cut.before cut = false := by simp [Moment.before]
  unfold Matter.byCompensation
  simp only [clock,complete,Bool.false_eq_true,if_false,self]
  split
  · simp only [improper_at m _ known ordinary improper understood]
    simp only [List.forIn_cons,self,Bool.false_eq_true,if_false]
    generalize List.eraseDups (α := Moment) _ = dates
    induction dates with
    | nil => rfl
    | cons x xs ih =>
      cases b : cut.before x <;> simpa [List.forIn_cons,b] using ih
  · rfl

/-- При полном неисполнении проверены исходный положительный размер двух
требований и их погашение. Оценка достаточности относится к данному срезу. -/
theorem Matter.total_satisfied [DecidableEq Key] [DecidableEq Party] (m : Matter Key Party Act)
    (cut known : Moment) (clock : known.before cut = false) (complete : m.file.completeThrough.before cut = false)
    (ordinary : m.special = none) (failure : m.failure = .total) (same : m.file.ref.duty = m.principalDuty)
    (understood : m.understood.atTime known = some true) (cover : m.coversPerformance = .decided true known)
    (fromDate : m.coverageFrom = some cut) (afterStart : cut.before m.file.ref.occurred = false)
    (rows : List (Receipt Key Party)) (validated : m.file.entries cut known compensationCredit = .ok rows)
    (paid : rows.any (·.amount > 0) = true)
    (observed : m.file.receipts.any (fun r => r.ref == m.file.ref && !cut.before r.when &&
      r.amount > 0 && compensationCredit r.credit) = true)
    (unique : ∀ p ∈ m.file.receipts, ∀ q ∈ m.file.receipts, q.ref = p.ref → q.id = p.id → q = p)
    (fine loss : Nat) (positive : 0 < fine+loss)
    (gross : m.compensationBalances {m.file with receipts := []} cut known = .ok (.payable (.ok fine) (.ok loss)))
    (net : m.compensationBalances m.file cut known = .ok (.payable (.ok 0) (.ok 0))) :
    m.byCompensation cut known = .ok (some .compensation) := by
  have self (t : Moment) : t.before t = false := by simp [Moment.before]
  have atCut : m.compensationAt cut known = .ok (some .compensation) := by
    simp [Matter.compensationAt,ordinary,failure,same,understood,established,cover,Matter.coverageStart,
      fromDate,afterStart,clock,self,validated,observed,paid,gross,net,Nat.ne_of_gt positive,
      Option.any,Option.getD,Except.mapError,pure,Except.pure,bind,Except.bind]
  let payments := m.file.receipts.filter (fun r => r.ref == m.file.ref && !cut.before r.when &&
      r.amount > 0 && compensationCredit r.credit)
  have has : payments.isEmpty = false := by
    obtain ⟨x,mem,ok⟩ := List.any_eq_true.mp observed
    have inside : x ∈ payments := List.mem_filter.mpr ⟨mem,ok⟩
    cases eq : payments <;> simp_all [List.isEmpty]
  have clean : payments.find? (fun p => !cut.before p.when && m.file.receipts.any (fun q =>
      q.ref == p.ref && q.id == p.id && !cut.before q.when && q != p)) = none := by
    have noBad (p : Receipt Key Party) (mem : p ∈ m.file.receipts) :
        m.file.receipts.any (fun q => q.ref == p.ref && q.id == p.id && !cut.before q.when && q != p) = false := by
      cases hit : m.file.receipts.any _ with
      | false => rfl
      | true =>
        obtain ⟨q,memq,bad⟩ := List.any_eq_true.mp hit
        simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at bad
        exact (bad.2 (unique p mem q memq bad.1.1.1 bad.1.1.2)).elim
    have subset (p : Receipt Key Party) (mem : p ∈ payments) := (List.mem_filter.mp mem).1
    generalize payments = xs at subset ⊢
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      have good := noBad p (subset _ (by simp))
      simp [List.find?,good,ih (fun q mem => subset q (by simp [mem]))]
  unfold Matter.byCompensation
  simp only [clock,complete,Bool.false_eq_true,if_false]
  dsimp only [payments] at has clean
  simp [has,List.forIn_cons,self,atCut,clean,pure,Except.pure,bind,Except.bind]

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

theorem Matter.status_of_compensation [DecidableEq Key] [DecidableEq Party] (m : Matter Key Party Act)
    (cut known : Moment) (clock : known.before cut = false) (day : m.performance.asOf = cut.day)
    (identity : m.file.ref = m.breach.ref ∧ m.contract = m.file.ref.contract ∧
      m.file.ref.debtor = m.performance.obligation.duty.debtor ∧
      m.file.ref.creditor = m.performance.obligation.duty.creditor)
    (started : cut.before m.file.ref.occurred = false) (ending : m.ending = none)
    (refusal : m.refusal = none) (substitute : m.substitute = none)
    (reason : Option Reason) (money : m.byCompensation cut known = .ok reason) :
    m.status cut known = .ok (reason.elim .retained Status.released) := by
  obtain ⟨ref,contract,debtor,creditor⟩ := identity
  cases reason <;> simp [Matter.status,clock,day,← ref,contract,debtor,creditor,started,
    Matter.byEnding,Matter.byRefusal,Matter.bySubstitute,ending,refusal,substitute,money,
    List.forIn,List.forIn.loop,Option.elim,pure,Except.pure,bind,Except.bind]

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
