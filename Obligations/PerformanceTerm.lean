import Obligations.DatedDuty
import Obligations.UnilateralExercise

/-! Сарбаш, гл. 2, § 8, с. 62–67. Вычисление срока в календарных днях.
Начало и конец периода включены. Нерабочие дни задаются для конкретного
казуса, по ст. 193 переносится последний день. Все остальные дни в этом
календаре рабочие. Часы работы организации и месячные сроки сюда не входят. -/

namespace Obligations.PerformanceTerm

structure Calendar where
  closedDays : List Nat := []

private def scan (closed : List Nat) (day : Nat) : Nat → Nat
  | 0 => day
  | fuel + 1 => if day ∈ closed then scan closed (day + 1) fuel else day

private theorem scanSpec (closed : List Nat) (fuel day : Nat) (lastOpen : day + fuel ∉ closed) :
    day ≤ scan closed day fuel ∧ scan closed day fuel ∉ closed ∧
      ∀ earlier, day ≤ earlier → earlier < scan closed day fuel → earlier ∈ closed := by
  induction fuel generalizing day with
  | zero => exact ⟨Nat.le_refl _, by simpa using lastOpen, fun _ lo hi => (Nat.not_lt_of_ge lo hi).elim⟩
  | succ n ih =>
    by_cases shut : day ∈ closed
    · have endOpen : day + 1 + n ∉ closed := by
        rwa [show day + 1 + n = day + (n + 1) by omega]
      obtain ⟨start, openDay, first⟩ := ih (day + 1) endOpen
      rw [scan, if_pos shut]
      refine ⟨by omega, openDay, ?_⟩
      intro i lo hi
      by_cases eq : i = day
      · simpa [eq] using shut
      · exact first i (by omega) hi
    · rw [scan, if_neg shut]
      exact ⟨Nat.le_refl _, shut, fun _ lo hi => (Nat.not_lt_of_ge lo hi).elim⟩

private theorem belowMax (days : List Nat) {n : Nat} (h : n ∈ days) :
    n ≤ days.foldr max 0 := by
  induction days with
  | nil => cases h
  | cons head tail ih =>
    cases h with
    | head => exact Nat.le_max_left ..
    | tail _ mem => exact Nat.le_trans (ih mem) (Nat.le_max_right ..)

def Calendar.lastDay (cal : Calendar) (nominal : Nat) : Nat :=
  scan cal.closedDays nominal (cal.closedDays.foldr max 0 + 1 - nominal)

theorem Calendar.firstOpenAtOrAfter (cal : Calendar) (nominal : Nat) :
    nominal ≤ cal.lastDay nominal ∧ cal.lastDay nominal ∉ cal.closedDays ∧
    ∀ earlier, nominal ≤ earlier → earlier < cal.lastDay nominal → earlier ∈ cal.closedDays := by
  apply scanSpec
  intro mem
  have bound := belowMax cal.closedDays mem
  omega

structure Window where
  first : Nat
  last : Nat
  ordered : first ≤ last
  deriving DecidableEq

def Window.extendEnd (w : Window) (cal : Calendar) : Window :=
  ⟨w.first, cal.lastDay w.last, Nat.le_trans w.ordered (cal.firstOpenAtOrAfter _).1⟩

inductive Allowance where
  | immediate
  | calendarDays (count : Nat) (positive : 0 < count)

def generalDemand : Allowance := .calendarDays 7 (by decide)
def loanDemand : Allowance := .calendarDays 30 (by decide)

/-- При немедленном исполнении день события не переносится автоматически.
Для периода в днях течение начинается на следующий день по ст. 191. -/
def Allowance.window (a : Allowance) (cal : Calendar) (event : Nat) : Window :=
  match a with
  | .immediate => ⟨event, event, Nat.le_refl _⟩
  | .calendarDays n positive =>
    (Window.mk (event + 1) (event + n) (by omega)).extendEnd cal

private def already (date : Option Nat) (asOf : Nat) : Option Nat := do
  let day ← date
  if day ≤ asOf then some day else none

/-- Юридически состоявшееся судебное признание наступления либо ненаступления
условия. Введено лишь для случая, когда уже установлены недобросовестное
поведение, требование добросовестной стороны и результат решения суда. -/
structure Ruling where
  availableOn : Nat
  recognizedOccurrence : Option Nat

structure Trigger where
  occurredOn : Option Nat
  ruling : Option Ruling := none

def Trigger.dateAsOf (trigger : Trigger) (asOf : Nat) : Option Nat :=
  match trigger.ruling with
  | some decision => if decision.availableOn ≤ asOf then already decision.recognizedOccurrence asOf
                     else already trigger.occurredOn asOf
  | none => already trigger.occurredOn asOf

inductive Term where
  | fixed (period : Window)
  | afterEvent (trigger : Trigger) (time : Allowance)
  | onDemand (demand : UnilateralExercise.Delivery) (time : Allowance := generalDemand)

/-- Период в календарных днях после прямо указанной в договоре даты.
Обе границы вычислимы при заключении договора, в том числе до этой даты.
Для действия с неизвестной заранее датой сохраняется afterEvent. -/
def Term.daysAfterDate (date count : Nat) (positive : 0 < count) : Term :=
  .fixed ⟨date + 1, date + count, by omega⟩

inductive Schedule where
  | awaitingEvent
  | awaitingDemand
  | determined (period : Window)
  deriving DecidableEq

def Term.schedule (term : Term) (cal : Calendar) (asOf : Nat) : Schedule :=
  match term with
  | .fixed period => .determined (period.extendEnd cal)
  | .afterEvent trigger time =>
    (trigger.dateAsOf asOf).elim .awaitingEvent (fun day => .determined (time.window cal day))
  | .onDemand demand time =>
    (already demand.day asOf).elim .awaitingDemand (fun day => .determined (time.window cal day))

/-- Независимые условия для окна исполнения. Последний день открыт,
а от номинального конца до него включительно слева все дни закрыты. -/
def Calendar.validDaysAfterDate (cal : Calendar) (date count : Nat) (w : Window) : Prop :=
  w.first = date + 1 ∧ date + count ≤ w.last ∧ w.last ∉ cal.closedDays ∧
    ∀ d, date + count ≤ d → d < w.last → d ∈ cal.closedDays

theorem daysAfterDate_realizes (cal : Calendar) (date count asOf : Nat) (positive : 0 < count) :
    ∃ w, (Term.daysAfterDate date count positive).schedule cal asOf = .determined w ∧
      cal.validDaysAfterDate date count w := by
  exact ⟨_, rfl, rfl, cal.firstOpenAtOrAfter (date + count)⟩

theorem daysAfterDate_compatible (cal : Calendar) (date count : Nat) (a b : Window)
    (ha : cal.validDaysAfterDate date count a) (hb : cal.validDaysAfterDate date count b) : a = b := by
  obtain ⟨af, al, ao, earlierA⟩ := ha
  obtain ⟨bf, bl, bo, earlierB⟩ := hb
  have ends : a.last = b.last := by
    apply Nat.le_antisymm <;> apply Nat.le_of_not_gt
    · exact fun lt => bo (earlierA _ bl lt)
    · exact fun lt => ao (earlierB _ al lt)
  cases a
  cases b
  simp_all

theorem daysAfterDate_agrees_when_observed (cal : Calendar) (date count asOf : Nat)
    (positive : 0 < count) (occurred : date ≤ asOf) :
    (Term.daysAfterDate date count positive).schedule cal asOf =
    (Term.afterEvent ⟨some date, none⟩ (.calendarDays count positive)).schedule cal asOf := by
  simp [Term.daysAfterDate, Term.schedule, Trigger.dateAsOf, already, occurred, Allowance.window]

/-- Полученная дата присоединяется к исходной обязанности и её истории.
Окончание срока и первый день просрочки различаются. -/
def Schedule.dated (schedule : Schedule) (duty : Obligation Party Act)
    (history : PerformanceHistory) : Option (DatedDuty Party Act) :=
  match schedule with
  | .determined w => some ⟨duty, w.last, history⟩
  | _ => none

def DatedDutyLateAtClose (d : DatedDuty Party Act) (asOf : Nat) : Prop :=
  d.dueDay < asOf ∧ d.DueAndOutstanding asOf

theorem finalDayNotLate (d : DatedDuty Party Act) : ¬ DatedDutyLateAtClose d d.dueDay :=
  fun h => Nat.lt_irrefl _ h.1

theorem nextDayLateIfPending (duty : Obligation Party Act) (due : Nat) :
    DatedDutyLateAtClose (⟨duty, due, .pending⟩) (due + 1) :=
  ⟨Nat.lt_succ_self _, Nat.le_succ _, trivial⟩

theorem demandSetsLastDay (cal : Calendar) (received asOf count : Nat)
    (pos : 0 < count) (known : received ≤ asOf) :
    (Term.onDemand (.received received) (.calendarDays count pos)).schedule cal asOf =
      .determined ((Window.mk (received + 1) (received + count) (by omega)).extendEnd cal) := by
  simp [Term.schedule, already, UnilateralExercise.Delivery.day, Allowance.window, known]


/-- Разумный срок для востребования уже установлен по обстоятельствам.
Оценивается инициатива должника на дату предложения. Последующий запрос
кредитора сам по себе не превращает прежнее молчание в просрочку должника. -/
def Term.mayInsistOnAcceptance (term : Term) (day reasonableEnd : Nat)
    (ruleDisplaced : Bool) : Bool :=
  match term with
  | .onDemand demand _ => !ruleDisplaced && decide (reasonableEnd < day) &&
      (already demand.day day).isNone
  | _ => false

def Term.creditorDelayOnRefusal (term : Term) (tenderDay reasonableEnd : Nat)
    (ruleDisplaced properTender refusedWithoutGround : Bool) : Bool :=
  term.mayInsistOnAcceptance tenderDay reasonableEnd ruleDisplaced &&
    properTender && refusedWithoutGround

/-- Реальный день действия кредитора (например, внесения аванса) и последний
допустимый день этого действия — самостоятельные факты. Причину неисполнения
должником и иные основания ответственности суд устанавливает отдельно. -/
def Trigger.creditorActionStillMissing (t : Trigger) (actionDue asOf : Nat) : Bool :=
  decide (actionDue < asOf) && (already t.occurredOn asOf).isNone

private def cal : Calendar := ⟨[18, 17]⟩

/-- Полученное в день 10 требование запускает дни 11–17. Если дни 17 и 18
нерабочие, последний день исполнения — 19. День 19 ещё входит в срок. -/
example :
    let term := Term.onDemand (.received 10)
    term.schedule cal 9 = .awaitingDemand ∧
    term.schedule cal 10 = .determined ⟨11, 19, by decide⟩ ∧
    (Term.onDemand (.deemedDelivered 10) loanDemand).schedule cal 10 =
      .determined ⟨11, 40, by decide⟩ := ⟨rfl, rfl, rfl⟩

/-- Та же дата используется при проверке ещё открытой обязанности.
В последний день исполнение уже причитается, а первый день опоздания —
следующий. Задержки принятия со стороны кредитора в примере нет. -/
example (duty : Obligation Party Act) :
    let term := Term.onDemand (.received 10)
    let d : DatedDuty Party Act := ⟨duty, 19, .pending⟩
    ((term.schedule cal 9).dated duty .pending) = none ∧
    ((term.schedule cal 19).dated duty .pending) = some d ∧ d.DueAndOutstanding 19 ∧
    ¬ DatedDutyLateAtClose d 19 ∧ DatedDutyLateAtClose d 20 :=
  ⟨rfl, rfl, ⟨Nat.le_refl _, trivial⟩, finalDayNotLate _, nextDayLateIfPending _ 19⟩

/-- За кредитором было исполнение, которое надо совершить к дню 5.
До внесения аванса в день 10 срок встречной поставки не запустился.
В другом варианте юридическую дату условия установил суд. -/
example :
    let actual : Trigger := ⟨some 10, none⟩
    let term := Term.afterEvent actual (.calendarDays 3 (by decide))
    let judicial := Term.afterEvent ⟨none, some ⟨20, some 10⟩⟩ (.calendarDays 3 (by decide))
    actual.creditorActionStillMissing 5 9 = true ∧ term.schedule {} 9 = .awaitingEvent ∧
    actual.creditorActionStillMissing 5 10 = false ∧ term.schedule {} 10 = .determined ⟨11, 13, by decide⟩ ∧
    judicial.schedule {} 19 = .awaitingEvent ∧ judicial.schedule {} 20 = .determined ⟨11, 13, by decide⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example :
    let term := Term.onDemand (.received 15)
    term.mayInsistOnAcceptance 8 8 false = false ∧ term.mayInsistOnAcceptance 9 8 false = true ∧
    term.creditorDelayOnRefusal 9 8 false true true = true ∧
    term.creditorDelayOnRefusal 9 8 false false true = false ∧
    term.creditorDelayOnRefusal 9 8 false true false = false ∧
    term.mayInsistOnAcceptance 15 8 false = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Obligations.PerformanceTerm
