import Obligations.PenaltyRecovery

/-! Сарбаш, гл. 5, § 4, пп. 1–3, с. 266–270. Простые проценты на сумму
просроченного денежного долга и убытки от той же просрочки. -/
namespace Obligations.Damages.DefaultInterest
open CurrencyClause (Nominal Rounding)
open Surety (Moment)
variable {Key Party Act : Type}

inductive Ground where | latePayment | wrongfulRetention | evasionOfRefund | unjustReceipt
  deriving DecidableEq

inductive Issue (Key : Type) where
  | damages (why : Damages.Issue Key) | scope | chronology | incomplete
  | rate (day : Nat) | dayCount (day : Nat) | responsibility (day : Nat) | rounding | penaltyTerms
  | compoundEvidence | reviewEvidence | reviewPeriod | invalidReduction | belowFloor (minimum : Nat)
  deriving DecidableEq

inductive Specific (Key : Type) where | statute (id : Key) | agreement (id : Key)

structure Rates (Key : Type) where
  /-- Номера дней 01.06.2015 и 01.08.2016 в календаре дела. -/
  depositsFrom : Nat
  keyFrom : Nat
  ruble : Key
  year : Nat → InterestForUse.Year
  /-- Опубликованная для федерального округа и валюты ставка, в б.п. -/
  deposits : Key → Key → Nat → Option Nominal
  keyRate : Nat → Option Nominal
  /-- Ставка, самостоятельно установленная для иной валюты или более
  ранней редакции с учётом применимых правил именно данного дела. -/
  otherApplicable : Key → Key → Nat → Option Nominal := fun _ _ _ => none
  /-- Если применим иной делитель, он устанавливается отдельно. Для периода
  до 01.06.2015 требуется явная квалификация и ставки, и делителя. -/
  divisor : Nat → Option Nat := fun _ => none

def Rates.ordinary [DecidableEq Key] (r : Rates Key) (district currency : Key) (day : Nat) : Except (Issue Key) Nominal := do
  if r.keyFrom ≤ r.depositsFrom then throw .chronology
  let rate := if day < r.depositsFrom then r.otherApplicable district currency day
    else if day < r.keyFrom then r.deposits district currency day
    else if currency == r.ruble then r.keyRate day else r.otherApplicable district currency day
  rate.elim (.error (.rate day)) pure

structure Account (Key Party : Type) where
  ref : Ref Key Party
  ground : Ground
  currency : Key
  /-- Округ, определённый по надлежащей привязке для данного права. -/
  district : Key
  /-- Юридически просроченная денежная сумма на начало каждого дня. -/
  incident : Penalty.Incident Key Party
  completeThrough : Moment
  rates : Rates Key
  special : Option (Specific Key × (Nat → Option Nominal)) := none
  shorterThrough : Option Nat := none
  rounding : Rounding := .exact
  /-- Корректировка базы по ст. 405–406 на конкретный день и дату оценки.
  При interest = true проверяется база процентов, иначе — самой просрочки.
  Исходный остаток графика сохраняется и после перерыва в начислении. -/
  baseDuringDelay : Option (Bool → Nat → Moment → Nat → Except (Issue Key) Nat) := none

def Account.eligibleBase (a : Account Key Party) (interest : Bool) (day : Nat) (asOf : Moment)
    (base : Nat) : Except (Issue Key) Nat := do
  let some adjust := a.baseDuringDelay | return base
  if base == 0 then return 0
  let due ← adjust interest day asOf base
  if due > base then throw .scope
  return due

structure Accrued where
  firstCharged : Option Nat := none
  lastCharged : Option Nat := none
  exact : Nominal := 0
  amount : Nat := 0
  deriving DecidableEq

def Rates.daily (r : Rates Key) (day base : Nat) (rate : Nominal) : Except (Issue Key) Nominal := do
  if let some days := r.divisor day then
    if h : 0 < days then
      return .reduced (base*rate.numerator) ((10000*days)*rate.denominator)
        (Nat.mul_pos (Nat.mul_pos (by decide) h) rate.positive)
    throw (.dayCount day)
  if day < r.depositsFrom then throw (.dayCount day)
  return InterestForUse.dailyAmountAtRate base rate (r.year day)

def Account.hasDelay [DecidableEq Key] [DecidableEq Party] (a : Account Key Party) (cut asOf : Moment) :
    Except (Issue Key) Bool := do
  if asOf.before cut then throw .chronology
  if cut.before a.ref.occurred then return false
  if a.completeThrough.before cut then throw .incomplete
  let i := a.incident
  let r := a.ref
  if i.debtId != r.duty || i.creditor != r.creditor || i.debtor != r.debtor then throw .scope
  if r.occurred.day > 0 && (i.breachOn (r.occurred.day-1)).getD 0 > 0 then throw .scope
  return (i.breachOn r.occurred.day).getD 0 > 0

def Account.charge [DecidableEq Key] (a : Account Key Party) (day base : Nat) (ordinaryOnly : Bool) :
    Except (Issue Key) Nominal := do
  let rate ← match a.special with
    | some (_,lookup) => if ordinaryOnly then a.rates.ordinary a.district a.currency day
                         else (lookup day).elim (.error (.rate day)) pure
    | none => a.rates.ordinary a.district a.currency day
  a.rates.daily day base rate

def Accrued.addDay (out : Accrued) (day : Nat) (charge : Nominal) : Accrued :=
  ⟨out.firstCharged.orElse (fun _ => some day),some day,InterestForUse.add out.exact charge,0⟩

def Accrued.close (out : Accrued) (rounding : Rounding) : Except (Issue Key) Accrued := do
  let amount ← (out.exact.quote .one rounding).mapError (fun _ => Issue.rounding)
  return {out with amount}

/-- Один эпизод. На день платежа база берётся до его зачисления. После
полного погашения отдельная последующая просрочка образует новый эпизод. -/
def Account.accrued [DecidableEq Key] [DecidableEq Party] (a : Account Key Party) (cut asOf : Moment)
    (ordinaryOnly := false) : Except (Issue Key) Accrued := do
  if !(← a.hasDelay cut asOf) then return {}
  let r := a.ref
  let i := a.incident
  let mut out : Accrued := {}
  let last := min cut.day (a.shorterThrough.getD cut.day)
  for day in [r.occurred.day:last+1] do
    let opening := (i.breachOn day).getD 0
    if opening == 0 then break
    if i.responsibleOn day == .excused then continue
    let base ← a.eligibleBase true day asOf opening
    if base == 0 then continue
    match i.responsibleOn day with
    | .excused => continue
    | .unknown => throw (.responsibility day)
    | .liable => pure ()
    out := out.addDay day (← a.charge day base ordinaryOnly)
  out.close a.rounding

/-- Одна валюта, исходный график и зачисленные платежи по основному долгу.
Операции уплаты процентов передаются отдельно через тот же реестр убытков. -/
def ofInstallments (contract episode currency district : Key) (debt : Security.Installments Key Party)
    (firstLate : Nat) (complete : Moment) (rates : Rates Key) (responsibility : Nat → Penalty.Liability) :
    Account Key Party :=
  {ref := ⟨contract,debt.id,episode,debt.debtor,debt.creditor,⟨firstLate,0⟩⟩,ground := .latePayment,
   currency,district,incident := Penalty.installmentDelay debt responsibility,completeThrough := complete,rates}

private def collectStarts (base : Nat → Nat) (prior : Nat) (wasOverdue : Bool)
    (starts : Array Nat) : Nat → List Nat
  | 0 => starts.toList
  | left+1 =>
    let day := prior+1
    let overdue := decide (0 < base day)
    let next := if overdue && !wasOverdue then starts.push day else starts
    collectStarts base day overdue next left

/-- Дни входа в просрочку в пределах выписки; база относится к началу дня. -/
def episodeStarts (base : Nat → Nat) (opened throughDay : Nat) : List Nat :=
  collectStarts base opened (decide (0 < base opened)) #[] (throughDay-opened)

/-- Начала непрерывных периодов просрочки по одному графику в пределах
предоставленной выписки. Остаток определяется по зачислениям в основной долг. -/
def installmentStarts (debt : Security.Installments Key Party) (throughDay : Nat) : List Nat :=
  let incident := Penalty.installmentDelay debt (fun _ => .liable)
  episodeStarts (fun day => (incident.breachOn day).getD 0) debt.openedOn throughDay

theorem mem_episodeStarts (base : Nat → Nat) (opened throughDay day : Nat) :
    day ∈ episodeStarts base opened throughDay ↔
      opened < day ∧ day ≤ throughDay ∧ base (day-1) = 0 ∧ 0 < base day := by
  have snoc (xs : List Nat) (x : Nat) : day ∈ xs ++ [x] ↔ day ∈ xs ∨ day = x := by
    induction xs with
    | nil => simp
    | cons y ys ih => simp [List.mem_cons,ih,or_assoc]
  have scan (n prior : Nat) (acc : Array Nat) :
      day ∈ collectStarts base prior (decide (0 < base prior)) acc n ↔ day ∈ acc.data ∨
        (prior < day ∧ day ≤ prior+n ∧ base (day-1) = 0 ∧ 0 < base day) := by
    induction n generalizing prior acc with
    | zero => simp [collectStarts]; omega
    | succ n ih =>
      simp only [collectStarts,ih]
      have ends : prior+1+n = prior+(n+1) := by omega
      by_cases eq : day = prior+1
      · subst day
        have within : prior+1 ≤ prior+(n+1) := by omega
        by_cases was : base prior = 0 <;> by_cases now : base (prior+1) = 0 <;>
          simp [was,now,Nat.pos_iff_ne_zero,Array.push_data,snoc,within]
      · have lower : prior+1 < day ↔ prior < day := by omega
        by_cases was : base prior = 0 <;> by_cases now : base (prior+1) = 0 <;>
          simp [was,now,Nat.pos_iff_ne_zero,Array.push_data,snoc,eq,lower,ends]
  unfold episodeStarts
  rw [scan]
  change (day ∈ ([] : List Nat) ∨ _) ↔ _
  simp only [List.not_mem_nil,false_or]
  omega

/-- Начало эпизода встречается в возвращённом списке ровно один раз. -/
theorem episode_start_multiplicity (base : Nat → Nat) (opened horizon start : Nat) :
    ((episodeStarts base opened horizon).filter (fun x => decide (x = start))).length =
      if start ∈ episodeStarts base opened horizon then 1 else 0 := by
  have push (xs : List Nat) (x : Nat) :
      ((xs ++ [x]).filter (fun x => decide (x = start))).length =
        (xs.filter (fun x => decide (x = start))).length + (if x = start then 1 else 0) := by
    induction xs with
    | nil => by_cases eq : x = start <;> simp [eq,List.filter]
    | cons y ys ih => by_cases eq : y = start <;> simp [eq,List.filter,ih] <;> omega
  have scan (n prior : Nat) (acc : Array Nat) (flag : Bool) :
      ((collectStarts base prior flag acc n).filter (fun x => decide (x = start))).length ≤
        (acc.data.filter (fun x => decide (x = start))).length + (if prior < start ∧ start ≤ prior+n then 1 else 0) := by
    induction n generalizing prior acc flag with
    | zero => simp [collectStarts]; omega
    | succ n ih =>
      simp only [collectStarts]
      split
      · have tail := ih (prior+1) (acc.push (prior+1)) (decide (0 < base (prior+1)))
        rw [Array.push_data,push] at tail
        split at tail <;> split at tail <;> split <;> omega
      · have tail := ih (prior+1) acc (decide (0 < base (prior+1)))
        split at tail <;> split <;> omega
  have bound : ((episodeStarts base opened horizon).filter (fun x => decide (x = start))).length ≤ 1 := by
    have result := scan (horizon-opened) opened #[] (decide (0 < base opened))
    change _ ≤ 0 + _ at result
    unfold episodeStarts
    split at result <;> omega
  generalize episodeStarts base opened horizon = xs at *
  have present : start ∈ xs ↔ 0 < (xs.filter (fun x => decide (x = start))).length := by
    clear bound
    induction xs with
    | nil => simp
    | cons x xs ih =>
      by_cases eq : x = start
      · simp [eq,List.filter]
      · simp [List.filter,eq,List.mem_cons,Ne.symm eq,ih]
  split
  · rename_i mem
    have := present.mp mem
    omega
  · rename_i absent
    apply Nat.eq_zero_of_not_pos
    exact fun pos => absent (present.mpr pos)

/-- От начала эпизода до указанного дня включительно база положительна
на каждое утро. Исключения из начисления проверяются отдельно. -/
def inEpisode (base : Nat → Nat) (start day : Nat) : Prop :=
  start ≤ day ∧ ∀ t, start ≤ t → t ≤ day → 0 < base t

theorem episode_partition (base : Nat → Nat) (opened horizon day : Nat)
    (initial : base opened = 0) (afterOpen : opened < day) (within : day ≤ horizon) :
    0 < base day ↔ ∃ start, start ∈ episodeStarts base opened horizon ∧ inEpisode base start day ∧
      ∀ other, other ∈ episodeStarts base opened horizon → inEpisode base other day → other = start := by
  have existsStart (d : Nat) (after : opened < d) (past : d ≤ horizon) (pos : 0 < base d) :
      ∃ s, s ∈ episodeStarts base opened horizon ∧ inEpisode base s d := by
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases boundary : base d = 0
      · exact ⟨d+1,(mem_episodeStarts ..).mpr ⟨after,past,by simpa using boundary,pos⟩,
          Nat.le_refl _,fun t lo hi => (Nat.le_antisymm hi lo).symm ▸ pos⟩
      · have earlier : opened < d := by by_cases eq : opened = d <;> first | subst d; contradiction | omega
        obtain ⟨s,mem,le,span⟩ := ih earlier (by omega) (by omega)
        exact ⟨s,mem,Nat.le_trans le (Nat.le_succ _),fun t lo hi => by
          by_cases eq : t = d+1
          · simpa [eq] using pos
          · exact span t lo (by omega)⟩
  constructor
  · intro pos
    obtain ⟨s,mem,active⟩ := existsStart day afterOpen within pos
    refine ⟨s,mem,active,?_⟩
    intro t listed ongoing
    have zs := ((mem_episodeStarts ..).mp mem).2.2.1
    have zt := ((mem_episodeStarts ..).mp listed).2.2.1
    by_cases earlier : s < t
    · have clash := active.2 (t-1) (by omega) (by have := ongoing.1; omega)
      omega
    · by_cases eq : s = t
      · exact eq.symm
      · have clash := ongoing.2 (s-1) (by omega) (by have := active.1; omega)
        omega
  · rintro ⟨s,_,active,_⟩
    exact active.2 day active.1 (Nat.le_refl _)

structure Claims (Key Party : Type) where
  ref : Ref Key Party
  currency : Key
  accrued : Accrued
  interest : Except (Issue Key) Nat
  damages : Except (Issue Key) Nat

def uncoveredLoss (interest loss : Nat) : Nat :=
  (Penalty.DamagesRule.offset.split interest loss).damages

/-- При доказанных убытках, до зачёта платежей и без ограничения ответственности. -/
theorem interestAndUncoveredLoss (interest loss : Nat) :
    interest + uncoveredLoss interest loss = max interest loss := by
  simp only [uncoveredLoss, Penalty.DamagesRule.split]
  omega

/-- Сокращение периода начисления процентов само по себе не устраняет
оснований для возмещения доказанных потерь за остальные дни просрочки.
При смешанных причинах статья ущерба должна охватывать относимую часть. -/
def Account.responsible (a : Account Key Party) (throughDay : Nat) (asOf : Moment := ⟨throughDay,24⟩) : Except (Issue Key) Bool := do
  let mut unknown := none
  for day in [a.ref.occurred.day:throughDay+1] do
    let opening := (a.incident.breachOn day).getD 0
    if opening == 0 then break
    if a.incident.responsibleOn day == .excused then continue
    match a.eligibleBase false day asOf opening with
    | .ok 0 => continue
    | .error (.responsibility d) => unknown := some d; continue
    | .error err => throw err
    | .ok _ => pure ()
    match a.incident.responsibleOn day with
    | .liable => return true
    | .unknown => unknown := some day
    | .excused => pure ()
  if let some day := unknown then throw (.responsibility day)
  return false

/-- В этой выписке применяются простые проценты на основной долг. Оценка
обеих сумм отдельна: неполнота доказательств убытков не меняет проценты. -/
def Account.claims [DecidableEq Key] [DecidableEq Party] (a : Account Key Party) (f : File Key Party)
    (cut asOf : Moment) : Except (Issue Key) (Claims Key Party) := do
  if f.ref != a.ref || a.currency != f.market.currency then throw .scope
  if asOf.before cut then throw .chronology
  if f.completeThrough.before cut then throw .incomplete
  let accrued ← a.accrued cut asOf
  if cut.before a.ref.occurred || (a.incident.breachOn a.ref.occurred.day).getD 0 == 0 then
    return ⟨a.ref,a.currency,accrued,.ok 0,.ok 0⟩
  if f.penalty.isSome then throw .penaltyTerms
  let eligible := a.responsible cut.day asOf
  let sums := PenaltyRecovery.settleAmounts f (eligible.mapError fun _ => Damages.Issue.liabilityEvidence)
    .chooseLoss (.ok 0) (.ok accrued.amount) cut asOf true
  let detailed := fun why => match why, eligible with
    | .liabilityEvidence, .error err => err
    | _, _ => Issue.damages why
  return ⟨a.ref,a.currency,accrued,sums.interest.mapError detailed,sums.damages.mapError detailed⟩

def Claims.duties (c : Claims Key Party) (pay : Key → Nat → Act) :=
  let due := Money.paymentDuty c.ref.debtor c.ref.creditor (pay c.currency)
  (c.interest.map due,c.damages.map due)

end Obligations.Damages.DefaultInterest
