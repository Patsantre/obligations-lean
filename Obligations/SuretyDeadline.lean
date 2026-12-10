import Obligations.SuretyExtinction

/-! Сарбаш, гл. 3, § 12, п. 6. Отдельный срок для каждого взноса.
Даты преобразуются в календарные дни, используемые журналом исполнения. -/
namespace Obligations.Surety
namespace Deadline

def leap (y : Nat) : Bool := y % 4 = 0 && (y % 100 != 0 || y % 400 = 0)

def monthLength (y : Nat) : Nat → Nat
  | 2 => if leap y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

structure Date where
  year : Nat
  month : Nat
  day : Nat
  valid : 0 < year ∧ 0 < month ∧ month ≤ 12 ∧ 0 < day ∧ day ≤ monthLength year month

private def ordinal (y m d : Nat) : Nat :=
  let prior := y - 1
  365 * prior + (prior / 4 - prior / 100 + prior / 400) +
    ((List.range (m-1)).map (fun i => monthLength y (i+1))).foldl (· + ·) 0 + d

def Date.serial (d : Date) : Nat := ordinal d.year d.month d.day

/-- Год по порядковому номеру дня, разбивка по 400-летним циклам. -/
def yearAt (serial : Nat) : Nat :=
  let n := serial - 1
  let inCycle := n % 146097
  let century := min 3 (inCycle / 36524)
  let inCentury := inCycle - century * 36524
  400 * (n / 146097) + century * 100 + 4 * (inCentury / 1461) +
    min 3 ((inCentury % 1461) / 365) + 1

def Date.afterYears (d : Date) (years : Nat) : Nat :=
  let y := d.year + years
  ordinal y d.month (min d.day (monthLength y d.month))

inductive MainTerm where
  | dated (agreed : Date)
  | undeterminedOrOnDemand

inductive Duration where
  | fixed (last : Date)
  | absent
  | untilActualPayment

inductive ClockRule where | fixed | annual | annualAfterSigning | biennial deriving DecidableEq
structure Window where
  rule : ClockRule
  last : Nat
  deriving DecidableEq

/-- При уже просроченном долге год отсчитывается от заключения
поручительства. Для досрочно истребованного долга берётся срок по графику.
Передаются установленные применимые нерабочие дни. -/
def window (cal : PerformanceTerm.Calendar) (signed : Date) (term : MainTerm) (duration : Duration) : Window :=
  match duration with
  | .fixed d => ⟨.fixed,cal.lastDay d.serial⟩
  | .absent | .untilActualPayment =>
    match term with
    | .undeterminedOrOnDemand => ⟨.biennial,cal.lastDay (signed.afterYears 2)⟩
    | .dated due =>
      if due.serial < signed.serial then ⟨.annualAfterSigning,cal.lastDay (signed.afterYears 1)⟩
      else ⟨.annual,cal.lastDay (due.afterYears 1)⟩

/-- Внутри одной составляющей одного взноса отрезок обозначает именно
указанную в обращении часть суммы. Единицы учёта идут от нуля. У двух
совпадающих обращений одна и та же разметка. -/
structure Band where
  first : Nat
  past : Nat
  deriving DecidableEq

def Band.all (amount : Nat) : Band := ⟨0,amount⟩

private def scan (past cursor : Nat) : List Band → Nat
  | [] => 0
  | b :: rest =>
    let stop := min past b.past
    (stop - max cursor b.first) + scan past (max cursor stop) rest

private theorem scanBound (past cursor : Nat) (bands : List Band) :
    scan past cursor bands ≤ past - cursor := by
  induction bands generalizing cursor with
  | nil => simp [scan]
  | cons b rest ih =>
    have remaining := ih (max cursor (min past b.past))
    simp only [scan]
    omega

private def insertBand (b : Band) : List Band → List Band
  | [] => [b]
  | front :: rest => if b.first ≤ front.first then b :: front :: rest else front :: insertBand b rest

/-- Размер объединения заявленных частей внутри непогашенного остатка.
Сортируем только границы; трудоёмкость не зависит от количества копеек. -/
def coveredUnits (unpaid : Band) (bands : List Band) : Nat :=
  scan unpaid.past unpaid.first (bands.foldr insertBand [])

theorem coveredWithinUnpaid (unpaid : Band) (bands : List Band) :
    coveredUnits unpaid bands ≤ unpaid.past - unpaid.first := scanBound .. 

inductive OrderState where
  | effective
  | cancelledOnObjections (onDay : Nat) (sameSuitOn : Option Nat)
  | otherCancellation (onDay : Nat)
  deriving DecidableEq

structure OrderHistory where
  /-- Подана надлежащая заявка мировому судье по правилам ГПК.
  Сумма всего требования указывается в рублях независимо от единицы журнала. -/
  properCivilApplication : Bool
  totalRubles : Nat
  issuedOn : Option Nat
  state : OrderState

inductive Procedure where
  | ordinary (route : FilingRoute)
  | paymentOrder (history : OrderHistory)

structure Submission (Id Party : Type) where
  debt : Id
  undertaking : Id
  claimant : Party
  respondent : Party
  tranche : Nat
  component : Component
  portion : Band
  filedOn : Nat
  procedure : Procedure
  withinDay : Option Nat := none

inductive Weight where | none | confirmed | needsAssessment deriving DecidableEq

/-- Для приказа учитываются даты выдачи, отмены и последующего иска
по тому же требованию. За пределами фактов КС РФ № 8-П отменённый
приказ сам по себе не даёт окончательного вывода. -/
def Procedure.weight (p : Procedure) (w : Window) (submitted asOf : Nat) : Weight :=
  if asOf < submitted || w.last < submitted then .none
  else match p with
  | .ordinary route => match route with
    | .court | .suretyInsolvencyRegister | .suretyLiquidationCommission => .confirmed
    | .mandatoryPretrialClaim | .informalDemand => .none
  | .paymentOrder h =>
    if !h.properCivilApplication then .none
    else match h.issuedOn with
    | none => .needsAssessment
    | some issued =>
      if issued < submitted || asOf < issued then .needsAssessment
      else match h.state with
      | .effective => .confirmed
      | .otherCancellation cancelled =>
        if issued ≤ cancelled && asOf < cancelled then .confirmed else .needsAssessment
      | .cancelledOnObjections cancelled suit =>
        if cancelled < issued then .needsAssessment
        else if asOf < cancelled then .confirmed
        else if suit.any (fun d => cancelled ≤ d && d ≤ asOf &&
            (d ≤ w.last || (w.rule = .annual && w.last < cancelled && h.totalRubles ≤ 500000)))
          then .confirmed else .needsAssessment

structure Protected where
  confirmed : Nat
  undecided : Nat
  deriving DecidableEq

def Protected.fromBands (unpaid : Band) (established possible : List Band) : Protected :=
  let known := coveredUnits unpaid established
  ⟨known, coveredUnits unpaid possible - known⟩

theorem protectionWithinUnpaid (unpaid : Band) (established possible : List Band) :
    let result := Protected.fromBands unpaid established possible
    result.confirmed + result.undecided ≤ unpaid.past - unpaid.first := by
  have h₁ := coveredWithinUnpaid unpaid established
  have h₂ := coveredWithinUnpaid unpaid possible
  simp only [Protected.fromBands]
  omega

variable {Id Party : Type}

private structure Evidence where
  firm : List Band := []
  possible : List Band := []

private def Evidence.add (e : Evidence) (band : Band) : Weight → Evidence
  | .none => e
  | .confirmed => ⟨band :: e.firm, band :: e.possible⟩
  | .needsAssessment => {e with possible := band :: e.possible}

private def intersections (xs ys : List Band) : List Band :=
  xs.bind fun x => ys.map fun y => ⟨max x.first y.first, min x.past y.past⟩

private def Submission.atLiquidation (f : Submission Id Party) (cut : Moment) : Weight :=
  let qualifies := match f.procedure with
    | .ordinary r => r != .informalDemand
    | .paymentOrder h => h.properCivilApplication
  if !qualifies || cut.day < f.filedOn then .none
  else if f.filedOn < cut.day then .confirmed
  else match f.withinDay with
    | none => .needsAssessment
    | some order => if order < cut.withinDay then .confirmed
        else if order = cut.withinDay then .needsAssessment else .none

/-- Платежи отнесены к начальным единицам той же составляющей взноса.
При ликвидации должника и истечении срока должна сохраниться одна и та же
часть требования по обоим основаниям. Для иной разбивки нужно сначала
установить соответствие сумм. -/
def protection [DecidableEq Id] [DecidableEq Party] (terms : Terms Id Party) (key : Id)
    (tranche : Nat) (component : Component) (unpaid : Band) (w : Window)
    (asOf : Nat) (filings : List (Submission Id Party)) (liquidation : Option Moment := none) :
    Protected := _root_.Id.run do
  let mut termEvidence : Evidence := {}
  let mut liquidationEvidence : Evidence := {}
  for f in filings do
    if f.debt = key && f.undertaking = terms.id && f.claimant = terms.creditor &&
        f.respondent = terms.surety && f.tranche = tranche && f.component = component &&
        terms.effectiveFrom ≤ f.filedOn && f.filedOn ≤ asOf && terms.activeOn f.filedOn then
      termEvidence := termEvidence.add f.portion (f.procedure.weight w f.filedOn asOf)
      if let some cut := liquidation then
        liquidationEvidence := liquidationEvidence.add f.portion (f.atLiquidation cut)
  let all : Evidence := ⟨[unpaid],[unpaid]⟩
  let limit := if asOf ≤ w.last then all else termEvidence
  let scope := if liquidation.any (fun cut => cut.day ≤ asOf) then liquidationEvidence else all
  return Protected.fromBands unpaid (intersections limit.firm scope.firm)
    (intersections limit.possible scope.possible)

theorem noLateFiling (p : Procedure) (w : Window) (filed asOf : Nat) (late : w.last < filed) :
    p.weight w filed asOf = .none := by simp [Procedure.weight,late]

end Deadline
end Obligations.Surety
