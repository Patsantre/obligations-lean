import Obligations.LiabilityLimits
import Obligations.PenaltyJudgment
import Obligations.CreditorConduct

/-! Сарбаш, гл. 5, § 1. Вторичная обязанность по конкретному нарушению.
Все суммы одного дела выражены в одной указанной валюте. -/
namespace Obligations.Damages
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {Key Party Act : Type}

/-- Освобождение за отдельный день и освобождение за весь эпизод имеют
разные последствия для пени, начисляемой за несколько дней. -/
inductive LiabilityFinding where
  | episode (status : Penalty.Liability)
  | onDay (status : Penalty.Liability)

-- Прежняя краткая запись означает вывод по эпизоду в целом.
instance : Coe Penalty.Liability LiabilityFinding := ⟨.episode⟩
abbrev LiabilityFinding.liable := episode .liable
abbrev LiabilityFinding.excused := episode .excused
abbrev LiabilityFinding.unknown := episode .unknown

structure Breach (Key Party : Type) where
  ref : Ref Key Party
  finding : LiabilityFinding

def Breach.liability (b : Breach Key Party) : Penalty.Liability :=
  match b.finding with
  | .episode status | .onDay status => status

/-- Датированный эпизод из того же источника, который определяет нарушение и
освобождение от ответственности при расчёте договорной неустойки. -/
def ofIncident (contract episode : Key) (i : Penalty.Incident Key Party) (stamp : Moment) :
    Option (Breach Key Party) :=
  (i.breachOn stamp.day).map (fun _ =>
    ⟨⟨contract,i.debtId,episode,i.debtor,i.creditor,stamp⟩,.onDay (i.responsibleOn stamp.day)⟩)

/-- Разовый штраф, который сам потерпевший обязан уплатить своему
контрагенту по другому договору. Сумма установлена без судебного снижения,
в валюте основного расчёта. Причинная связь с исходным нарушением
проверяется при оценке этой статьи ущерба. -/
def downstreamFine [DecidableEq Key] [DecidableEq Party] (r : Ref Key Party) (head : Key)
    (i : Penalty.Incident Key Party) (clause : Penalty.Clause Key) (onDay known : Moment)
    (cause : Evidence) : Except (Issue Key) (Head Key) := do
  if i.debtor != r.creditor || i.creditor == r.debtor || i.creditor == i.debtor ||
      clause.debtId != i.debtId || clause.tariff.dailyBps != 0 then throw .scope
  if onDay.before r.occurred || known.before onDay then throw .chronology
  let assessed ← (i.accrued none (some clause) ⟨onDay.day,some onDay.day⟩ onDay.day).mapError (fun _ => Issue.penaltyEvidence)
  let sum := assessed.elim 0 Penalty.Accrued.amount
  return ⟨head,onDay,cause,.actual (.established sum known)⟩

inductive Credit (Key : Type) where
  /-- Фактически устранена эта часть конкретного реального ущерба.
  Денежная оценка дана по тому же основанию, что и оценка потери. -/
  | restored (head : Key) | paidDamages | paidPenalty | paidInterest395
  /-- Зачисление в счёт судебной неустойки по указанному судебному акту. -/
  | paidCourtAward (judgment : Key)
  deriving DecidableEq

structure Receipt (Key Party : Type) where
  ref : Ref Key Party
  id : Key
  currency : Key
  when : Moment
  known : Moment
  credit : Credit Key
  amount : Nat
  deriving DecidableEq

structure PenaltyAward (Key Party : Type) where
  ref : Ref Key Party
  currency : Key
  rule : Penalty.DamagesRule
  /-- Применимая сумма за тот же эпизод, в том числе с учётом ст. 333. -/
  decision : Penalty.Decision
  /-- Последний момент нарушения, за который рассчитана данная сумма. -/
  accruedThrough : Moment
  known : Moment

/-- Хронология самого решения и его доступность на выбранном срезе. -/
def PenaltyAward.checkPeriod (p : PenaltyAward Key Party) (cut asOf : Moment) :
    Except (Issue Key) Unit :=
  if p.accruedThrough.before p.ref.occurred || p.known.before p.accruedThrough then .error .chronology
  else if cut.before p.accruedThrough || asOf.before p.known then .error .penaltyEvidence
  else .ok ()

structure Gain (Key : Type) where
  earned : Moment
  attributable : Evidence
  amount : Amount Key

structure File (Key Party : Type) where
  ref : Ref Key Party
  market : Market Key
  /-- Известна история последствий и возмещений по оцениваемую дату. -/
  completeThrough : Moment
  heads : List (Head Key)
  /-- Установленный доход нарушителя именно от данного нарушения,
  сопоставимый с упущенной выгодой этого кредитора (п. 2 ст. 15). -/
  infringerIncome : Option (Gain Key) := none
  receipts : List (Receipt Key Party) := []
  limit : Limit := .full
  penalty : Option (PenaltyAward Key Party) := none
  limitTerms : Option (LimitTerms Key Party) := none
  creditorConduct : List (CreditorConduct.Review Key Party) := []
  /-- Суммы, уже исключённые специальным расчётом конкретной статьи убытков. -/
  prior404 : List (Key × Nat) := []

def File.boundedDamages [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (amount : Nat) (cut asOf : Moment) : Except (Issue Key) Nat := do
  let some terms := f.limitTerms | return ← f.limit.apply amount asOf
  if terms.ref != f.ref then throw .scope
  terms.bound f.limit amount cut asOf

structure Award (Party Act : Type) where
  /-- Учтённый в данном расчёте ущерб. При взыскании только неустойки
  показатели ущерба, упущенной выгоды и восстановления не оцениваются. -/
  actual : Nat := 0
  profit : Nat := 0
  restored : Nat := 0
  damages : Nat := 0
  penalty : Nat := 0
  damagesDuty : Option (Obligation Party Act) := none
  penaltyDuty : Option (Obligation Party Act) := none
  furtherReduction404 : Nat := 0

/-- История фактически зачтённых сумм по выбранным основаниям. Для оценки
одной санкции нужны только её платежи. Конфликтующий идентификатор всё
равно выявляется, если он затрагивает запрошенную проводку. -/
def File.entries [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (cut asOf : Moment)
    (includeCredit : Credit Key → Bool := fun _ => true) : Except (Issue Key) (List (Receipt Key Party)) := do
  let rows := f.receipts.filter (fun row => row.ref == f.ref && !cut.before row.when)
  let mut seen := []
  for row in rows do
    if !includeCredit row.credit then continue
    if row.when.before f.ref.occurred || row.known.before row.when then throw .chronology
    if asOf.before row.known then throw (.factNeeded row.id)
    if row.currency != f.market.currency then throw .scope
    if rows.any (fun other => other.id == row.id && other != row) then throw (.conflictingEntry row.id)
    if seen.any (fun (other : Receipt Key Party) => other.id == row.id) then continue
    if let .restored id := row.credit then
      if !f.heads.any (fun h => h.id == id && !row.when.before h.arises && (h.harm matches .actual _)) then throw .scope
    seen := row :: seen
  return seen

def sumCredits [DecidableEq Key] (receipts : List (Receipt Key Party)) (kind : Credit Key) :=
  receipts.foldl (fun n r => if r.credit == kind then n+r.amount else n) 0

def File.actionable [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (breach : Option (Breach Key Party))
    (cut asOf : Moment) (forPeriodPenalty := false) : Except (Issue Key) Bool := do
  if asOf.before cut then throw .chronology
  if f.completeThrough.before cut then throw .incomplete
  let some b := breach | return false
  if b.ref != f.ref then throw .scope
  if cut.before b.ref.occurred then return false
  if forPeriodPenalty && (b.finding matches .onDay _) then return true
  if b.liability == .excused then return false
  if b.liability == .unknown then throw .liabilityEvidence
  return true

structure Loss where
  actual : Nat
  profit : Nat
  restored : Nat
  furtherReduction404 : Nat := 0

def Loss.net (s : Loss) := s.actual-s.restored+s.profit-s.furtherReduction404

/-- Новые расходы по тому же нарушению не изменяют размер вычета из
охваченной решением суммы. Остаток совпадает с раздельным учётом статей. -/
theorem netAfterLaterExpense [DecidableEq Key] [DecidableEq Party]
    (review : CreditorConduct.Review Key Party) (ref : Ref Key Party) (currency : Key)
    (cut asOf : Moment) (covered earlierExclusion deduction later : Nat)
    (checked : review.deduction ref currency cut asOf covered earlierExclusion = .ok deduction) :
    (Loss.mk (covered + later) 0 0 (min deduction (covered + later))).net =
      (Loss.mk covered 0 0 deduction).net + later := by
  have bound := CreditorConduct.deductionBounded review ref currency cut asOf covered earlierExclusion deduction checked
  simp only [Loss.net, Nat.sub_zero, Nat.add_zero]
  omega

/-- Потери после оценки отдельных статей и сумма уже учтённых
исключений для общей проверки поведения кредитора. -/
def File.itemize [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (receipts : List (Receipt Key Party))
    (cut asOf : Moment) : Except (Issue Key) (Loss × Nat) := do
  if f.limitTerms.any (fun terms => terms.ref != f.ref) then throw .scope
  let actualOnly := (f.limitTerms.bind (·.statute)).any (·.actualOnly)
  let mut actual := 0
  let mut profit := 0
  let mut restored := 0
  let mut reducedActual := 0
  let mut reducedProfit := 0
  let mut prior404 := 0
  let mut ids := []
  for review in f.creditorConduct do
    if let .head id := review.target then
      if !cut.before review.throughTime && (!f.heads.any (·.id == id) || review.ref != f.ref) then throw .scope
  for h in f.heads do
    if actualOnly && !(h.harm matches .actual _) then continue
    if ids.contains h.id then throw (.conflictingEntry h.id)
    if h.arises.before f.ref.occurred then throw .chronology
    ids := h.id :: ids
    let v ← h.value f.market cut asOf
    actual := actual+v.actual
    profit := profit+v.profit
    let returned := min v.actual (sumCredits receipts (.restored h.id))
    restored := restored+returned
    if !cut.before h.arises && h.attributable.atTime asOf == some true then
      let earlier := ((f.prior404.filter (·.1 == h.id)).map Prod.snd).eraseDups
      if earlier.length > 1 then throw (.conflictingEntry h.id)
      let excluded := earlier.head?.getD 0
      prior404 := prior404+excluded
      if let some review ← CreditorConduct.select f.creditorConduct f.ref (.head h.id) cut then
        let coveredNet ← match h.harm with
          | .actual (.reviewedExpense _ _ stamp covered) => do
            if stamp != review.throughTime then throw .scope
            let earlier := receipts.filter fun row => !stamp.before row.when
            let net := covered - sumCredits earlier (.restored h.id)
            if net + excluded == 0 && review.order.any (fun o =>
                !asOf.before o.known && (o.base != 0 || o.remaining != 0)) then
              throw (.conflictingEntry review.id)
            pure net
          | _ => pure (v.actual-returned+v.profit)
        let reduction ← review.deduction f.ref f.market.currency cut asOf coveredNet excluded
        if h.harm matches .actual _ then reducedActual := reducedActual + min reduction (v.actual-returned)
        else reducedProfit := reducedProfit + min reduction v.profit
  let mut incomeFloor := 0
  if !actualOnly then
    if let some gain := f.infringerIncome then
      if gain.earned.before f.ref.occurred then throw .chronology
      if !cut.before gain.earned then
        let some caused := gain.attributable.atTime asOf | throw (.factNeeded f.ref.episode)
        if caused then incomeFloor ← gain.amount.value f.market f.ref.episode asOf
  let fullProfit := max profit incomeFloor
  let headReduction := reducedActual + (fullProfit - max (profit-reducedProfit) incomeFloor)
  return (⟨actual,fullProfit,restored,headReduction⟩,prior404+headReduction)

def File.assessLoss [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (receipts : List (Receipt Key Party))
    (cut asOf : Moment) : Except (Issue Key) Loss := do
  let (base,prior) ← f.itemize receipts cut asOf
  let mut reduction := base.furtherReduction404
  if let some review ← CreditorConduct.select f.creditorConduct f.ref .allDamages cut then
    reduction := reduction + (← review.deduction f.ref f.market.currency cut asOf base.net prior)
  return {base with furtherReduction404 := reduction}

def File.award [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (breach : Option (Breach Key Party))
    (cut asOf : Moment) (pay : Key → Nat → Act) : Except (Issue Key) (Award Party Act) := do
  let spansDays := f.penalty.any (fun p => f.ref.occurred.day < p.accruedThrough.day)
  if !(← f.actionable breach cut asOf (forPeriodPenalty := spansDays)) then return {}
  let rule := f.penalty.elim Penalty.DamagesRule.chooseLoss (·.rule)
  let duty := Money.paymentDuty f.ref.debtor f.ref.creditor (pay f.market.currency)
  if let some p := f.penalty then
    if p.ref != f.ref || p.currency != f.market.currency then throw .scope
    p.checkPeriod cut asOf
    if !p.decision.orderedAmounts then throw .penaltyEvidence
    if let some review ← CreditorConduct.select f.creditorConduct f.ref .penalty cut then
      if review.throughTime.day != p.accruedThrough.day then throw .penaltyEvidence
      let further ← review.deduction f.ref f.market.currency cut asOf p.decision.after404
        (p.decision.accrued-p.decision.after404)
      if further != 0 then throw .penaltyEvidence
    if rule == .exclusive || rule == .choosePenalty then
      let receipts ← f.entries cut asOf (· == .paidPenalty)
      let remaining := p.decision.awarded - sumCredits receipts .paidPenalty
      return {penalty := remaining, penaltyDuty := duty remaining}
  let receipts ← f.entries cut asOf
  let s ← if ← f.actionable breach cut asOf then f.assessLoss receipts cut asOf else pure ⟨0,0,0,0⟩
  let d := rule.split (f.penalty.elim 0 (·.decision.awarded)) s.net
  let uncovered ← f.boundedDamages d.damages cut asOf
  let paidPenalty := sumCredits receipts .paidPenalty
  let paidDamages := sumCredits receipts .paidDamages
  let damages := rule.remaining uncovered paidDamages d.penalty paidPenalty
  let penalty := rule.remaining d.penalty paidPenalty uncovered paidDamages
  return ⟨s.actual,s.profit,s.restored,damages,penalty,duty damages,duty penalty,s.furtherReduction404⟩

theorem restorationOfOneHeadBounded (proven returned : Nat) :
    proven - min proven returned + min proven returned = proven := by omega

theorem noBreachNoSecondaryDuty [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (cut asOf : Moment) (pay : Key → Nat → Act) (dated : asOf.before cut = false)
    (complete : f.completeThrough.before cut = false) :
    f.award none cut asOf pay = .ok {} := by
  simp [File.award,File.actionable,dated,complete]
  rfl

end Obligations.Damages
