import Audit.Paragraphs
import Audit.DatedObservations

namespace Obligations.Audit.CourtOffsetConsistency
open Consistency PenaltyConsistency OffsetDamagesConsistency

variable {K P : Type} [DecidableEq K] [DecidableEq P]

theorem registered :
    Paragraphs.Specializes court (Paragraphs.entry ⟨.security,4⟩).statement ∧
    Paragraphs.Specializes (OffsetDamagesConsistency.model K P)
      (Paragraphs.entry ⟨.liability,2⟩).statement :=
  ⟨.direct,.typeArg K (.typeArg P (.arg inferInstance (.arg inferInstance .direct)))⟩

theorem tariff_registered (i : Fin 28) (applies : i = 1 ∨ i = 2 ∨ i = 3) :
    Paragraphs.Specializes (PenaltyConsistency.model (K := K) (P := P))
      (Paragraphs.entry ⟨.security,i⟩).statement := by
  rcases applies with rfl | rfl | rfl <;> exact .typeArg K (.arg inferInstance (.typeArg P .direct))

/-- Расчёт за один эпизод. Сумму санкции задаёт судебное решение.
Сведения об убытках, платежах и обе даты при этом сохраняются. -/
def settlement (a : Assessment CourtHistory Penalty.MinimumUnitReading)
    (ledger : OffsetDamagesConsistency.History K P) (award : Nat) :
    Assessment (OffsetDamagesConsistency.History K P) Unit :=
  ⟨{ledger with sanction := award},a.cut,a.knownThrough,()⟩

inductive Outcome where
  | openMinimum
  | settled (award penalty damages : Nat)
  deriving DecidableEq

def Outcome.award : Outcome → Option Nat
  | .openMinimum => none
  | .settled n _ _ => some n

def fits (a : Assessment CourtHistory Penalty.MinimumUnitReading)
    (ledger : OffsetDamagesConsistency.History K P) (o : Outcome) : Prop :=
  Composition.Witness court a o.award ∧ match o with
    | .openMinimum => court.gap a ()
    | .settled n p d => Composition.Witness (OffsetDamagesConsistency.model K P)
        (settlement a ledger n) (p,d)

/-- Любое допустимое судебное решение продолжается до совместного исхода.
Даже при нескольких допустимых размерах ни один из них не теряется. -/
theorem extend_award (a : Assessment CourtHistory Penalty.MinimumUnitReading)
    (ledger : OffsetDamagesConsistency.History K P)
    (records : (OffsetDamagesConsistency.model K P).admissible (settlement a ledger 0))
    (choice : Option Nat) (w : Composition.Witness court a choice) :
    ∃ o, o.award = choice ∧ fits a ledger o := by
  cases choice with
  | none => exact ⟨.openMinimum,rfl,w,w.1.1,w.1.2.1,w.1.2.2.1⟩
  | some n =>
    have ok : (OffsetDamagesConsistency.model K P).admissible (settlement a ledger n) := records
    obtain ⟨⟨p,d⟩,result⟩ := offset_realizable (settlement a ledger n) ok
    exact ⟨.settled n p d,rfl,w,result⟩

theorem jointly_settled (a : Assessment CourtHistory Penalty.MinimumUnitReading)
    (ledger : OffsetDamagesConsistency.History K P) (valid : court.admissible a)
    (records : (OffsetDamagesConsistency.model K P).admissible (settlement a ledger 0)) :
    ∃ o, fits a ledger o := by
  obtain ⟨choice,w⟩ := court_realizable a valid
  obtain ⟨o,_,joined⟩ := extend_award a ledger records choice w
  exact ⟨o,joined⟩

theorem settled_total (a : Assessment CourtHistory Penalty.MinimumUnitReading)
    (ledger : OffsetDamagesConsistency.History K P)
    (joint : fits a ledger (.settled n p d)) :
    p + d = max n ledger.loss.net - (Damages.sumCredits ledger.penalties .paidPenalty +
      Damages.sumCredits ledger.damages .paidDamages) := joint.2.1.2

theorem minimum_stays_open (a : Assessment CourtHistory Penalty.MinimumUnitReading)
    (ledger : OffsetDamagesConsistency.History K P) (valid : court.admissible a)
    (gap : court.gap a ()) (joint : fits a ledger o) : o = .openMinimum := by
  cases o with
  | openMinimum => rfl
  | settled n p d =>
    obtain ⟨one,floor,reading⟩ := gap
    have decision := joint.1.1.1
    change Penalty.decideAmount a.history.accrued none a.history.findings (some n)
      a.history.floor a.reading = .ok _ at decision
    rw [floor,reading] at decision
    have charge : a.history.accrued = ⟨a.history.accrued.origin,1⟩ := by
      cases h : a.history.accrued with
      | mk origin amount => rw [h] at one; cases one; rfl
    rw [charge] at decision
    exact False.elim (no_book_award_at_minimum _ _ valid.2 _ _ decision)

/-- Проверка записи по делу, в котором суд рассматривал только ст. 333.
Ключ эпизода и конец периода поступают из материалов судебного рассмотрения. -/
structure Hearing (K P : Type) where
  ref : Damages.Ref K P
  currency : K
  throughTime : Surety.Moment
  assessment : Assessment CourtHistory Penalty.MinimumUnitReading

def Hearing.readFiled (h : Hearing K P) (file : Damages.File K P) :
    Except (Damages.Issue K) Nat :=
  if h.assessment.knownThrough.before h.assessment.cut then .error .chronology
  else do
    let some record := file.penalty | throw .penaltyEvidence
    if record.ref != h.ref || file.ref != h.ref || record.currency != h.currency ||
        file.market.currency != h.currency || record.rule != .offset then throw .scope
    let a := h.assessment
    if record.accruedThrough != h.throughTime then throw .penaltyEvidence
    record.checkPeriod a.cut a.knownThrough
    let decision ← (Penalty.decideAmount a.history.accrued none a.history.findings
      (some record.decision.awarded) a.history.floor a.reading).mapError fun
        | .minimumUnitUnresolved => Damages.Issue.minimumPenaltyUnitUnresolved
        | _ => .penaltyEvidence
    if decision != record.decision then throw .penaltyEvidence
    return decision.awarded

theorem filedPeriod_exact (record : Damages.PenaltyAward K P) (cut asOf : Surety.Moment) :
    record.checkPeriod cut asOf = .ok () ↔
      record.accruedThrough.before record.ref.occurred = false ∧
      record.known.before record.accruedThrough = false ∧ cut.before record.accruedThrough = false ∧
      asOf.before record.known = false := by
  unfold Damages.PenaltyAward.checkPeriod
  repeat' split <;> simp_all
  intro first second
  simp_all

/-- При неизменных материалах и периоде увеличение горизонтов оценки
сохраняет уже принятую запись. Остатки при этом подлежат новому расчёту. -/
theorem readFiled_later (h : Hearing K P) (file : Damages.File K P) (cut asOf : Surety.Moment)
    (laterCut : cut.before h.assessment.cut = false)
    (laterKnown : asOf.before h.assessment.knownThrough = false)
    (dated : asOf.before cut = false)
    (accepted : h.readFiled file = .ok n) :
    Hearing.readFiled {h with assessment := {h.assessment with cut, knownThrough := asOf}} file = .ok n := by
  have initial : h.assessment.knownThrough.before h.assessment.cut = false := by
    cases stamp : h.assessment.knownThrough.before h.assessment.cut with
    | false => rfl
    | true => simp [Hearing.readFiled,stamp,throw,MonadExceptOf.throw] at accepted
  cases filed : file.penalty with
  | none => simp [Hearing.readFiled,initial,dated,filed,throw,MonadExceptOf.throw] at accepted
  | some record =>
    cases early : record.checkPeriod h.assessment.cut h.assessment.knownThrough with
    | error err =>
      simp [Hearing.readFiled,initial,dated,filed,early,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at accepted
      repeat' first | split at accepted | contradiction
    | ok u =>
      cases u
      obtain ⟨start,known,ends,visible⟩ := (filedPeriod_exact ..).mp early
      have later := (filedPeriod_exact record cut asOf).mpr
        ⟨start,known,DatedObservations.le_trans ends laterCut,DatedObservations.le_trans visible laterKnown⟩
      simp [Hearing.readFiled,initial,dated,filed,early,later] at accepted ⊢
      exact accepted

private theorem award_witness (a : Assessment CourtHistory Penalty.MinimumUnitReading)
    (valid : court.admissible a)
    (decision : Penalty.decideAmount a.history.accrued none a.history.findings (some proposed)
      a.history.floor a.reading = .ok d) : Composition.Witness court a (some d.awarded) := by
  have grounds := valid.2
  change a.history.findings.review a.history.accrued.origin = .mayReduce at grounds
  have computed := decision
  simp only [Penalty.decideAmount,bind,Except.bind,pure,Except.pure,grounds] at computed
  split at computed <;> repeat' first | split at computed | contradiction
  all_goals cases computed
  all_goals simp_all [court,Composition.Witness,Penalty.decideAmount,grounds,Option.any,
    bind,Except.bind,pure,Except.pure] <;> constructor <;> intros <;> omega

theorem filed_witness (h : Hearing K P) (file : Damages.File K P) (valid : court.admissible h.assessment)
    (accepted : h.readFiled file = .ok n) : Composition.Witness court h.assessment (some n) := by
  unfold Hearing.readFiled at accepted
  split at accepted
  next => contradiction
  cases filed : file.penalty <;> rw [filed] at accepted
  case none => contradiction
  case some record =>
    dsimp only at accepted
    iterate 2 (split at accepted; next => contradiction)
    cases period : record.checkPeriod h.assessment.cut h.assessment.knownThrough <;> rw [period] at accepted
    case error => contradiction
    simp only [bind,Except.bind,pure,Except.pure] at accepted
    cases checked : Penalty.decideAmount h.assessment.history.accrued none h.assessment.history.findings
        (some record.decision.awarded) h.assessment.history.floor h.assessment.reading with
    | error err => rw [checked] at accepted; cases err <;> contradiction
    | ok result =>
      rw [checked] at accepted
      by_cases same : result = record.decision
      · simp [Except.mapError,bind,Except.bind,same,pure,Except.pure] at accepted
        have witness := award_witness _ valid checked
        have amount : result.awarded = n := by simpa [same] using accepted
        exact amount ▸ witness
      · simp [Except.mapError,bind,Except.bind,same,pure,Except.pure,throw,MonadExceptOf.throw] at accepted

theorem filed_joint (h : Hearing K P) (ledger : OffsetDamagesConsistency.History K P)
    (valid : court.admissible h.assessment)
    (records : (OffsetDamagesConsistency.model K P).admissible (settlement h.assessment ledger 0))
    (accepted : h.readFiled ledger.file = .ok n) :
    ∃ p d, fits h.assessment ledger (.settled n p d) := by
  obtain ⟨o,choice,joined⟩ := extend_award _ ledger records _ (filed_witness h ledger.file valid accepted)
  cases o with
  | openMinimum => contradiction
  | settled v p d => cases choice; exact ⟨p,d,joined⟩

/-- Новые сведения об убытках и платежах требуют проверки новой ведомости.
Идентифицированное судебное решение переносится с прежней ведомости. -/
theorem later_ledger_joint (h : Hearing K P) (previous : Damages.File K P)
    (ledger : OffsetDamagesConsistency.History K P) (cut asOf : Surety.Moment)
    (laterCut : cut.before h.assessment.cut = false)
    (laterKnown : asOf.before h.assessment.knownThrough = false)
    (sameCase : ledger.file.ref = previous.ref)
    (currency : ledger.file.market.currency = previous.market.currency)
    (sameRecord : ledger.file.penalty = previous.penalty)
    (accepted : h.readFiled previous = .ok n)
    (valid : court.admissible {h.assessment with cut,knownThrough := asOf})
    (records : (OffsetDamagesConsistency.model K P).admissible
      (settlement {h.assessment with cut,knownThrough := asOf} ledger 0)) :
    ∃ p d, fits {h.assessment with cut,knownThrough := asOf} ledger (.settled n p d) := by
  let next := {h with assessment := {h.assessment with cut,knownThrough := asOf}}
  apply filed_joint next ledger valid records
  have prior := readFiled_later h previous cut asOf laterCut laterKnown valid.1 accepted
  unfold Hearing.readFiled at prior ⊢
  simpa only [next,sameCase,currency,sameRecord] using prior

structure TariffFile (K P : Type) extends PenaltyConsistency.History K P where
  ref : Damages.Ref K P
  currency : K

/-- Для разового штрафа расчёт по закону и соглашению относится к дню
самого нарушения. Более поздняя дата судебной оценки остаётся отдельной. -/
def Hearing.tariffAssessment (h : Hearing K P) (terms : TariffFile K P) :
    Assessment (PenaltyConsistency.History K P) Unit :=
  ⟨terms.toHistory,h.ref.occurred,h.assessment.knownThrough,()⟩

def Hearing.checkTariff (h : Hearing K P) (terms : TariffFile K P) (file : Damages.File K P) :
    Except (Damages.Issue K) Unit := do
  let i := terms.incident
  if terms.ref != h.ref || terms.currency != h.currency || file.ref != h.ref ||
      file.market.currency != h.currency || i.debtId != h.ref.duty ||
      i.debtor != h.ref.debtor || i.creditor != h.ref.creditor ||
      h.throughTime.day != h.ref.occurred.day then throw .scope
  if h.throughTime.before h.ref.occurred || h.assessment.cut.before h.throughTime ||
      h.assessment.knownThrough.before h.assessment.cut then throw .chronology
  let charge ← (terms.toHistory.accrualOn h.ref.occurred.day).mapError fun _ => Damages.Issue.penaltyEvidence
  if charge != some h.assessment.history.accrued then throw .penaltyEvidence

def Hearing.readWithTariff (h : Hearing K P) (terms : TariffFile K P)
    (file : Damages.File K P) : Except (Damages.Issue K) Nat := do
  h.checkTariff terms file
  h.readFiled file

theorem tariff_witness (h : Hearing K P) (terms : TariffFile K P) (file : Damages.File K P)
    (incident : PenaltyConsistency.model.admissible (h.tariffAssessment terms))
    (checked : h.checkTariff terms file = .ok ()) :
    Composition.Witness PenaltyConsistency.model (h.tariffAssessment terms) (some h.assessment.history.accrued) := by
  apply (accrual_witness_iff _ incident _).mpr
  unfold Hearing.checkTariff at checked
  dsimp only at checked
  iterate 2 (split at checked; next => contradiction)
  cases eq : terms.toHistory.accrualOn h.ref.occurred.day with
  | error err => simp [eq,Except.mapError,bind,Except.bind,pure,Except.pure] at checked
  | ok charge =>
    by_cases same : charge = some h.assessment.history.accrued
    · exact eq.trans (congrArg Except.ok same)
    · simp [eq,same,Except.mapError,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at checked

theorem tariff_filed_joint (h : Hearing K P) (terms : TariffFile K P)
    (ledger : OffsetDamagesConsistency.History K P)
    (incident : PenaltyConsistency.model.admissible (h.tariffAssessment terms))
    (valid : court.admissible h.assessment)
    (records : (OffsetDamagesConsistency.model K P).admissible (settlement h.assessment ledger 0))
    (accepted : h.readWithTariff terms ledger.file = .ok n) :
    Composition.Witness PenaltyConsistency.model (h.tariffAssessment terms) (some h.assessment.history.accrued) ∧
    ∃ p d, fits h.assessment ledger (.settled n p d) := by
  cases check : h.checkTariff terms ledger.file with
  | error err => simp [Hearing.readWithTariff,check,bind,Except.bind] at accepted
  | ok unit =>
    exact ⟨tariff_witness h terms ledger.file incident check,filed_joint h ledger valid records
      (by simpa [Hearing.readWithTariff,check,bind,Except.bind] using accepted)⟩

/-- На стадии до записи решения допустимые варианты суда включают пробел
основной трактовки. Каждый такой вариант продолжается до общего исхода. -/
theorem tariff_pending_joint (h : Hearing K P) (terms : TariffFile K P)
    (ledger : OffsetDamagesConsistency.History K P)
    (incident : PenaltyConsistency.model.admissible (h.tariffAssessment terms))
    (checked : h.checkTariff terms ledger.file = .ok ()) (unfiled : ledger.file.penalty = none)
    (valid : court.admissible h.assessment)
    (records : (OffsetDamagesConsistency.model K P).admissible (settlement h.assessment ledger 0)) :
    Composition.Witness PenaltyConsistency.model (h.tariffAssessment terms) (some h.assessment.history.accrued) ∧
    h.readFiled ledger.file = .error .penaltyEvidence ∧ (∃ o, fits h.assessment ledger o) ∧
    ∀ choice, Composition.Witness court h.assessment choice → ∃ o, o.award = choice ∧ fits h.assessment ledger o := by
  refine ⟨tariff_witness h terms ledger.file incident checked,?_,jointly_settled _ ledger valid records,
    extend_award _ ledger records⟩
  simp [Hearing.readFiled,valid.1,unfiled,throw,MonadExceptOf.throw]
  rfl

private def review (amount : Nat) (r : Penalty.MinimumUnitReading) :
    Assessment CourtHistory Penalty.MinimumUnitReading :=
  ⟨⟨⟨.contract,amount⟩,{debtor := .other, courtRaisedAndDiscussed := true, clearlyDisproportionate := true},0⟩,⟨5,0⟩,⟨5,0⟩,r⟩

private def ledger : OffsetDamagesConsistency.History String String :=
  let ref : Damages.Ref String String := ⟨"поставка","товар","просрочка","Д","К",⟨1,0⟩⟩
  let receipt : Damages.Receipt String String := ⟨ref,"платёж","рубль",⟨3,0⟩,⟨3,0⟩,.paidDamages,80⟩
  let head : Damages.Head String := ⟨"ущерб",⟨2,0⟩,.decided true ⟨2,0⟩,.actual (.established 100 ⟨2,0⟩)⟩
  let file : Damages.File String String := {ref,market := {place := "склад", currency := "рубль"},completeThrough := ⟨5,0⟩,heads := [head],receipts := [receipt]}
  ⟨file,40,⟨100,0,0,0⟩,[],[],[receipt]⟩

private theorem supportedLedger (n : Nat) (r : Penalty.MinimumUnitReading) :
    (OffsetDamagesConsistency.model String String).admissible (settlement (review n r) ledger 0) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example : fits (review 1 .bookGap) ledger .openMinimum := by
  obtain ⟨o,w⟩ := jointly_settled (review 1 .bookGap) ledger ⟨rfl,rfl⟩ (supportedLedger 1 .bookGap)
  exact minimum_stays_open (review 1 .bookGap) ledger ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ w ▸ w

example : fits (review 40 .bookGap) ledger (.settled 10 10 10) := by
  have courtWitness : Composition.Witness court (review 40 .bookGap) (some 10) :=
    ⟨⟨rfl,by decide,by decide,by decide⟩,fun _ _ _ h => Nat.le_trans h (by decide : min 40 0 ≤ 10)⟩
  obtain ⟨o,choice,joined⟩ := extend_award _ ledger (supportedLedger 40 .bookGap) _ courtWitness
  cases o with
  | openMinimum => contradiction
  | settled n p d =>
    cases choice
    have same : (p,d) = (10,10) := joined.2.1.1
    cases same
    exact joined

private def hearing (amount : Nat) (r : Penalty.MinimumUnitReading) : Hearing String String :=
  ⟨ledger.file.ref,"рубль",⟨2,0⟩,review amount r⟩

private def record : Damages.PenaltyAward String String :=
  ⟨ledger.file.ref,"рубль",.offset,⟨40,40,10⟩,⟨2,0⟩,⟨4,0⟩⟩

private def filed (record : Damages.PenaltyAward String String) :=
  {ledger.file with penalty := some record}

private theorem filedChecks : (hearing 40 .bookGap).readFiled (filed record) = .ok 10 ∧
    (hearing 40 .bookGap).readFiled (filed {record with ref := {record.ref with episode := "порча"}}) = .error .scope ∧
    (hearing 40 .bookGap).readFiled (filed {record with currency := "евро"}) = .error .scope ∧
    (hearing 40 .bookGap).readFiled (filed {record with known := ⟨5,1⟩}) = .error .penaltyEvidence ∧
    (hearing 40 .bookGap).readFiled (filed {record with decision := ⟨40,30,10⟩}) = .error .penaltyEvidence ∧
    (hearing 1 .bookGap).readFiled (filed {record with decision := ⟨1,1,1⟩}) =
      .error .minimumPenaltyUnitUnresolved := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example : let h := hearing 40 .bookGap
    Hearing.readFiled {h with assessment := {h.assessment with knownThrough := ⟨4,0⟩}} (filed record) =
      .error .chronology := rfl

example : fits (review 40 .bookGap) {ledger with file := filed record} (.settled 10 10 10) := by
  obtain ⟨p,d,joined⟩ := filed_joint (hearing 40 .bookGap) {ledger with file := filed record}
    ⟨rfl,rfl⟩ (supportedLedger 40 .bookGap) (n := 10) rfl
  have same : (p,d) = (10,10) := joined.2.1.1
  cases same
  exact joined

private def afterLastPayment : OffsetDamagesConsistency.History String String :=
  let receipt : Damages.Receipt String String :=
    ⟨ledger.file.ref,"доплата","рубль",⟨6,0⟩,⟨6,0⟩,.paidDamages,20⟩
  let f := filed record
  {ledger with file := {f with receipts := f.receipts ++ [receipt],completeThrough := ⟨6,0⟩}, damages := receipt :: ledger.damages}

example : fits {review 40 .bookGap with cut := ⟨6,0⟩, knownThrough := ⟨6,0⟩}
    afterLastPayment (.settled 10 0 0) := by
  obtain ⟨p,d,joined⟩ := later_ledger_joint (hearing 40 .bookGap) (filed record)
    afterLastPayment ⟨6,0⟩ ⟨6,0⟩ rfl rfl rfl rfl rfl filedChecks.1
    ⟨rfl,rfl⟩ (by exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)
  have same : (p,d) = (0,0) := joined.2.1.1
  cases same
  exact joined

private def fixedTerms (amount : Nat) : TariffFile String String :=
  let incident : Penalty.Incident String String :=
    ⟨ledger.file.ref.duty,ledger.file.ref.debtor,ledger.file.ref.creditor,.contract,
      fun day => if day = 1 then some 100 else none,fun _ => .liable⟩
  let clause : Penalty.Clause String :=
    {debtId := incident.debtId,form := .signedDocument,agreedForThisBreach := true,tariff := fixed amount}
  ⟨⟨incident,clause,amount,0,false,false,rfl⟩,ledger.file.ref,"рубль"⟩

private def terms := fixedTerms 40

private def fineHearing := {hearing 40 .bookGap with throughTime := ⟨1,1⟩}
private def fineRecord := {record with accruedThrough := fineHearing.throughTime}

example : fineHearing.readWithTariff terms (filed fineRecord) = .ok 10 ∧
    fineHearing.readWithTariff {terms with statuteApplies := true,statutory := 40}
      (filed fineRecord) = .error .penaltyEvidence ∧
    fineHearing.readWithTariff {terms with incident := {terms.incident with creditor := "другой кредитор"}}
      (filed fineRecord) = .error .scope ∧
    fineHearing.readWithTariff {terms with ref := {terms.ref with episode := "порча"}}
      (filed fineRecord) = .error .scope ∧
    fineHearing.readWithTariff {terms with currency := "евро"} (filed fineRecord) = .error .scope :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

example :
    let h := {fineHearing with assessment := review 1 .bookGap}
    let filedUnit := filed {fineRecord with decision := ⟨1,1,1⟩}
    h.readWithTariff (fixedTerms 1) filedUnit = .error .minimumPenaltyUnitUnresolved ∧
    Hearing.readWithTariff {h with assessment := review 1 .keepMinimum} (fixedTerms 1) filedUnit = .ok 1 :=
  ⟨rfl,rfl⟩

example :
    let fitted := {ledger with file := filed fineRecord}
    Composition.Witness PenaltyConsistency.model (fineHearing.tariffAssessment terms)
        (some ⟨.contract,40⟩) ∧ fits fineHearing.assessment fitted (.settled 10 10 10) := by
  obtain ⟨tariff,p,d,joined⟩ := tariff_filed_joint fineHearing terms {ledger with file := filed fineRecord}
    ⟨rfl,⟨100,rfl⟩,rfl⟩ ⟨rfl,rfl⟩ (supportedLedger 40 .bookGap)
    (n := 10) (by exact rfl)
  have both : (p,d) = (10,10) := joined.2.1.1
  cases both
  exact ⟨tariff,joined⟩

end Obligations.Audit.CourtOffsetConsistency
