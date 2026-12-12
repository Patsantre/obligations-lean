import Audit.ChoiceConsistency
import Obligations.CourtAwardPayment
import Audit.JointComposition
import Audit.ScheduleBalance
import Audit.IndividualThingConsistency
import Audit.FullDamagesConsistency
import Obligations.FacultativeTiming
import Obligations.PerformanceInKind

namespace Obligations.Audit.InKindConsistency
open Consistency PerformanceInKind

structure History (Party Act : Type) where
  hearing : Case Party Act
  record : CourtRecord hearing

inductive Source where | record | noRequest | personalDefence

/-- Постоянная ставка за полный период по одному уже идентифицированному
судебному акту. Учитываются история исполнения и возражения ответчика. -/
def court (Party Act : Type) : Model (History Party Act) Unit Source Unit Nat Nat where
  admissible a := a.knownThrough.before a.cut = false ∧ a.history.hearing.asOf ≤ a.cut.day
  possible a amount := match a.history.record with
    | .noInKindOrder | .inKindOnly _ => amount = 0
    | .periodicAward _ _ start _ rate _ =>
      let endDay := match a.history.hearing.obligation.history with
        | .pending => a.cut.day
        | .fulfilled e => min a.cut.day e.day
      amount = rate * (endDay - start)
  derives a rule _ amount := match rule with
    | .record => amount = a.history.record.accrued a.cut.day
    | .noRequest => ¬ a.history.hearing.penaltyRequestedByCreditor ∧ amount = 0
    | .personalDefence => ¬ a.history.hearing.claimFacts.PassesTwoChecks ∧ amount = 0
  satisfies outcome _ amount := outcome = amount
  gap _ _ := False

theorem court_realizable (Party Act : Type) : JointlyRealizable (court Party Act) := by
  intro a _
  obtain ⟨⟨hearing, record⟩, cut, asOf, reading⟩ := a
  refine ⟨record.accrued cut.day, ?_, ?_⟩
  · cases record with
    | noInKindOrder | inKindOnly => rfl
    | periodicAward =>
      cases he : hearing.obligation.history <;> simp [court, CourtRecord.accrued, PerformanceHistory.missedPeriods, he]
  · intro rule _ amount h
    cases rule with
    | record => exact h.symm
    | noRequest => exact (noRequestNoAccrual (c := hearing) h.1 record cut.day).trans h.2.symm
    | personalDefence =>
      have noOrder := noOrderAfterPersonalDefence (c := hearing) h.1 record
      change record.accrued cut.day = amount
      rw [noOrder]
      exact h.2.symm

theorem court_compatible (Party Act : Type) : Compatible (court Party Act) :=
  joint_implies_compatible _ (court_realizable Party Act)

open ChoiceOfPerformance FacultativeTiming

/-- Предмет и срок требования и период начисления по судебному акту
выводятся из той же истории основного исполнения и факультативной замены. -/
theorem facultative_court_outcome [DecidableEq Act] (debtor creditor : Party)
    (terms : Facultative (Content Act)) (agreementOn due : Nat) (late : Bool)
    (main : PerformanceHistory) (tender : SubstituteTender (Content Act))
    (a : Assessment (History Party Act) Unit) (valid : (court Party Act).admissible a)
    (same : a.history.hearing.obligation = datedMain debtor creditor terms agreementOn due late main tender) :
    let c := a.history.hearing
    let original := DatedDuty.mk ⟨debtor,creditor,terms.main⟩ due main
    (∀ p, c.MayDemandInKind creditor debtor p ↔
      p = terms.main ∧ original.DueAndOutstanding c.asOf ∧
      ¬ (MustTakeAt terms agreementOn due late main tender c.asOf ∧
        ∃ d, tender.creditedOn = some d ∧ d ≤ c.asOf) ∧ ¬ ∃ src, c.excludesCoercion src) ∧
    ∃ amount, Composition.Witness (court Party Act) a amount ∧
      amount = match a.history.record with
        | .noInKindOrder | .inKindOnly _ => 0
        | .periodicAward _ _ start _ rate _ => rate * main.missedPeriods start
            (substituteCut terms agreementOn due late main tender a.cut.day) := by
  dsimp only
  constructor
  · intro p
    simp only [Case.MayDemandInKind,Case.BasisForCoercion,same,substitute_outstanding,Obligation.MatchesClaim]
    change ((creditor = creditor ∧ debtor = debtor ∧ p = terms.main) ∧ _) ↔ _
    simp [and_assoc]
  · obtain ⟨amount,possible,laws⟩ := court_realizable Party Act a valid
    refine ⟨amount,⟨possible,laws⟩,?_⟩
    have observed : amount = a.history.record.accrued a.cut.day := laws .record () _ rfl
    rw [observed]
    cases a.history.record with
    | noInKindOrder | inKindOnly => rfl
    | periodicAward _ _ start _ rate _ =>
      simp only [CourtRecord.accrued,same,substitute_periods]

/-- При бездействии до рассмотрения дела связывает предмет требования после
просрочки с принуждением в натуре. В последний день срока проверяется
отдельная граница между наступившим сроком и уже истёкшим сроком. -/
theorem facultative_inaction_hearing [DecidableEq Act] (debtor creditor : Party)
    (h : ChoiceConsistency.Inaction Act) (a : Assessment (History Party Act) Unit)
    (valid : (court Party Act).admissible a) (agreementOn : Nat) (late : Bool)
    (w : PerformanceTerm.Window) (scheduled : h.due.schedule h.calendar a.history.hearing.asOf = .determined w)
    (t : SubstituteTender (Content Act)) (future : a.history.hearing.asOf < t.offeredOn)
    (same : a.history.hearing.obligation = datedMain debtor creditor h.terms agreementOn w.last late .pending t) :
    let c := a.history.hearing
    let choice : Assessment (ChoiceConsistency.Inaction Act) Unit := ⟨h,⟨c.asOf,0⟩,⟨c.asOf,0⟩,()⟩
    ∃ selected amount, Composition.Witness (ChoiceConsistency.facultative Act) choice selected ∧
      Composition.Witness (court Party Act) a amount ∧
      (∀ p, c.MayDemandInKind creditor debtor p ↔
        (selected = some p ∨ (c.asOf = w.last ∧ p = h.terms.main)) ∧ ¬ ∃ src, c.excludesCoercion src) := by
  intro c choice
  obtain ⟨o,possible,rules⟩ := ChoiceConsistency.facultative_realizable Act choice (by simp [choice,ChoiceConsistency.facultative,Surety.Moment.before])
  obtain ⟨demand,n,courtWitness,_⟩ := facultative_court_outcome debtor creditor h.terms agreementOn w.last late .pending t a valid same
  refine ⟨o,n,⟨possible,rules⟩,courtWitness,?_⟩
  have noTender : ¬ MustTakeAt h.terms agreementOn w.last late .pending t c.asOf :=
    fun accepted => Nat.not_le_of_lt future accepted.1
  have output (p : Content Act) : o = some p ↔ w.last < c.asOf ∧ p = h.terms.main := by
    change ((∃ v, h.due.schedule h.calendar c.asOf = .determined v ∧ v.last < c.asOf) ∧ o = some h.terms.main) ∨
      (¬ (∃ v, h.due.schedule h.calendar c.asOf = .determined v ∧ v.last < c.asOf) ∧ o = none) at possible
    rw [scheduled] at possible
    simp only [PerformanceTerm.Schedule.determined.injEq,exists_eq_left'] at possible
    rcases possible with ⟨past,rfl⟩ | ⟨waiting,rfl⟩
    · simp [past,eq_comm]
    · simp [waiting]
  intro p
  rw [demand,output]
  change (p = h.terms.main ∧ (w.last ≤ c.asOf ∧ True) ∧ _ ∧ _) ↔ _
  simp only [noTender,false_and,not_false_eq_true,true_and,and_true]
  constructor
  · rintro ⟨subject,time,clear⟩
    exact ⟨(Nat.lt_or_eq_of_le time).elim (fun past => Or.inl ⟨past,subject⟩)
      (fun today => Or.inr ⟨today.symm,subject⟩),clear⟩
  · rintro ⟨(⟨past,subject⟩ | ⟨today,subject⟩),clear⟩
    · exact ⟨subject,Nat.le_of_lt past,clear⟩
    · exact ⟨subject,Nat.le_of_eq today.symm,clear⟩

/-- После начала присуждённого периода прирост за следующий день равен
ставке, умноженной на остаток неделимой обязанности по книге гл. 6.
На дневном срезе все исполнения этого дня уже проведены. -/
theorem periodic_increment_from_book [DecidableEq K] [DecidableEq P]
    (c : Case P A) (basis : c.BasisForOrder) (req : c.penaltyRequestedByCreditor)
    (start rate day : Nat) (afterJudgment : c.asOf ≤ start) (positive : 0 < rate)
    (started : start ≤ day) (contract duty episode : K) (opens horizon cut seen : Surety.Moment)
    (order : Nat) (cutDay : cut.day = day) (posted : order ≤ cut.withinDay)
    (opened : cut.before opens = false) (clock : seen.before cut = false)
    (complete : horizon.before cut = false) :
    let award := CourtRecord.periodicAward basis req start afterJudgment rate positive
    let s := Delay.Schedule.ofDatedDuty contract duty episode c.obligation opens horizon order
    ∃ n, (ScheduleBalance.book s false).remaining (Discharge.Target.ofRef s.ref) cut seen = .ok n ∧
      award.accrued (day+1) = award.accrued day + rate*n := by
  dsimp only
  refine ⟨_,ScheduleBalance.dated_remaining contract duty episode c.obligation opens horizon cut seen
    order opened clock complete,?_⟩
  simp only [CourtRecord.accrued]
  rw [← Nat.mul_add]
  apply congrArg (rate * ·)
  cases c.obligation.history with
  | pending => simp [PerformanceHistory.missedPeriods]; omega
  | fulfilled e =>
    by_cases future : day < e.day
    · simp [PerformanceHistory.missedPeriods,Surety.Moment.before,cutDay,future]; omega
    · have passed : cut.before ⟨e.day,order⟩ = false := by
        simp [Surety.Moment.before,cutDay,future,Nat.not_lt.mpr posted]
      simp [PerformanceHistory.missedPeriods,passed]; omega

/-- Расчёт за весь период только по ежедневным остаткам книги. -/
def awardFromBook [DecidableEq K] [DecidableEq P] (b : Discharge.Book K P) (key : Discharge.Target K P)
    (start rate order : Nat) (seen : Surety.Moment) : Nat → Except (Damages.Issue K) Nat
  | 0 => .ok 0
  | count+1 => do
    let previous ← awardFromBook b key start rate order seen count
    let n ← b.remaining key ⟨start+count,order⟩ seen
    return previous + rate*n

theorem periodic_award_from_book [DecidableEq K] [DecidableEq P]
    (c : Case P A) (basis : c.BasisForOrder) (req : c.penaltyRequestedByCreditor)
    (start rate count : Nat) (afterJudgment : c.asOf ≤ start) (positive : 0 < rate)
    (contract duty episode : K) (opens horizon seen : Surety.Moment) (order : Nat)
    (available : ∀ i < count, let cut : Surety.Moment := ⟨start+i,order⟩
      cut.before opens = false ∧ seen.before cut = false ∧ horizon.before cut = false) :
    let award := CourtRecord.periodicAward basis req start afterJudgment rate positive
    let s := Delay.Schedule.ofDatedDuty contract duty episode c.obligation opens horizon order
    awardFromBook (ScheduleBalance.book s false) (Discharge.Target.ofRef s.ref) start rate order seen count =
      .ok (award.accrued (start+count)) := by
  dsimp only
  induction count with
  | zero =>
    cases h : c.obligation.history <;>
      simp [awardFromBook,CourtRecord.accrued,h,PerformanceHistory.missedPeriods,
        Nat.sub_eq_zero_of_le (Nat.min_le_left _ _)]
  | succ count ih =>
    obtain ⟨opened,clock,complete⟩ := available count (Nat.lt_succ_self _)
    obtain ⟨n,book,increment⟩ := periodic_increment_from_book c basis req start rate (start+count)
      afterJudgment positive (by omega) contract duty episode opens horizon ⟨start+count,order⟩
      seen order rfl (Nat.le_refl _) opened clock complete
    have earlier := ih (fun i hi => available i (by omega))
    simp [awardFromBook,earlier,book,bind,Except.bind,pure,Except.pure,increment]
    exact increment.symm

structure DeliveryHistory (K P A : Type) extends History P A where
  debtor : P
  creditor : P
  terms : Facultative (Content A)
  agreementOn : Nat
  due : Nat
  late : Bool
  main : PerformanceHistory
  tender : SubstituteTender (Content A)
  contract : K
  duty : K
  episode : K
  opens : Surety.Moment
  horizon : Surety.Moment
  order : Nat

def DeliveryHistory.schedule (h : DeliveryHistory K P A) :=
  Delay.Schedule.ofDatedDuty h.contract h.duty h.episode h.hearing.obligation h.opens h.horizon h.order

private def DeliveryHistory.stock (h : DeliveryHistory K P A) (cut : Surety.Moment) : Nat :=
  match h.hearing.obligation.history with
  | .pending => 1
  | .fulfilled e => if cut.before ⟨e.day,h.order⟩ then 1 else 0

private def DeliveryHistory.amountByBook [DecidableEq K] [DecidableEq P]
    (h : DeliveryHistory K P A) (day : Nat) (seen : Surety.Moment) : Except (Damages.Issue K) Nat :=
  match h.record with
  | .noInKindOrder | .inKindOnly _ => .ok 0
  | .periodicAward _ _ start _ rate _ => awardFromBook (ScheduleBalance.book h.schedule false)
      (Discharge.Target.ofRef h.schedule.ref) start rate h.order seen (day-start)

private def inBook (h : DeliveryHistory K P A) (cut seen : Surety.Moment) :=
  cut.before h.opens = false ∧ seen.before cut = false ∧ h.horizon.before cut = false

private theorem amountByBook_correct [DecidableEq K] [DecidableEq P] (h : DeliveryHistory K P A)
    (day : Nat) (seen : Surety.Moment)
    (available : ∀ d, h.hearing.asOf ≤ d → d < day → inBook h ⟨d,h.order⟩ seen) :
    h.amountByBook day seen = .ok (h.record.accrued day) := by
  unfold DeliveryHistory.amountByBook
  cases h.record with
  | noInKindOrder | inKindOnly => rfl
  | periodicAward basis req start after rate positive =>
    by_cases began : start ≤ day
    · have eq := periodic_award_from_book h.hearing basis req start rate (day-start) after positive
        h.contract h.duty h.episode h.opens h.horizon seen h.order
        (fun i hi => available (start+i) (by omega) (by omega))
      rwa [show start+(day-start) = day by omega] at eq
    · dsimp only
      rw [show day-start = 0 by omega]
      cases he : h.hearing.obligation.history <;>
        simp [awardFromBook,CourtRecord.accrued,PerformanceHistory.missedPeriods,he,
          Nat.sub_eq_zero_of_le (show day ≤ start by omega),
          Nat.sub_eq_zero_of_le (Nat.le_trans (Nat.min_le_left day _) (show day ≤ start by omega))]

structure DeliveryOutcome (A : Type) where
  demand : Content A → Prop
  remaining : Nat
  award : Nat

inductive DeliveryFinding (K A : Type) where
  | demand (p : Content A) (answer : Prop)
  | balance (result : Except (Damages.Issue K) Nat)
  | award (source : Source) (amount : Nat)
  | bookAward (result : Except (Damages.Issue K) Nat)

private def asCourt (a : Assessment (DeliveryHistory K P A) Unit) : Assessment (History P A) Unit :=
  ⟨a.history.toHistory,a.cut,a.knownThrough,()⟩

def deliveryModel (K P A : Type) [DecidableEq K] [DecidableEq P] [DecidableEq A] :
    Model (DeliveryHistory K P A) Unit Unit Unit (DeliveryFinding K A) (DeliveryOutcome A) where
  admissible a := let h := a.history
    (court P A).admissible (asCourt a) ∧ h.hearing.obligation =
      datedMain h.debtor h.creditor h.terms h.agreementOn h.due h.late h.main h.tender ∧
      inBook h a.cut a.knownThrough ∧
      ∀ d, h.hearing.asOf ≤ d → d < a.cut.day → inBook h ⟨d,h.order⟩ a.knownThrough
  possible a o := let h := a.history
    let day := h.hearing.asOf
    let original := DatedDuty.mk ⟨h.debtor,h.creditor,h.terms.main⟩ h.due h.main
    (∀ p, o.demand p ↔ p = h.terms.main ∧ original.DueAndOutstanding day ∧
      ¬ (MustTakeAt h.terms h.agreementOn h.due h.late h.main h.tender day ∧
        ∃ d, h.tender.creditedOn = some d ∧ d ≤ day) ∧ ¬ ∃ src, h.hearing.excludesCoercion src) ∧
      o.remaining = h.stock a.cut ∧ (court P A).possible (asCourt a) o.award
  derives a _ _ f := let h := a.history
    match f with
    | .demand p answer => answer ↔ h.hearing.MayDemandInKind h.creditor h.debtor p
    | .balance result => result = (ScheduleBalance.book h.schedule false).remaining
        (Discharge.Target.ofRef h.schedule.ref) a.cut a.knownThrough
    | .award source amount => (court P A).derives (asCourt a) source () amount
    | .bookAward result => result = h.amountByBook a.cut.day a.knownThrough
  satisfies o _ f := match f with
    | .demand p answer => answer ↔ o.demand p
    | .balance result => result = .ok o.remaining
    | .award _ amount => o.award = amount
    | .bookAward result => result = .ok o.award
  gap _ _ := False

theorem delivery_jointly_realizable [DecidableEq K] [DecidableEq P] [DecidableEq A] :
    JointlyRealizable (deliveryModel K P A) := by
  intro a valid
  let h := a.history
  obtain ⟨courtOk,same,access,days⟩ := valid
  obtain ⟨demand,amount,witness,_⟩ := facultative_court_outcome h.debtor h.creditor h.terms
    h.agreementOn h.due h.late h.main h.tender (asCourt a) courtOk same
  refine ⟨⟨h.hearing.MayDemandInKind h.creditor h.debtor,h.stock a.cut,amount⟩,
    ⟨demand,rfl,witness.1⟩,?_⟩
  intro _ _ f law
  cases f with
  | demand _ _ => exact law
  | balance result => exact law.trans (ScheduleBalance.dated_remaining h.contract h.duty h.episode
      h.hearing.obligation h.opens h.horizon a.cut a.knownThrough h.order access.1 access.2.1 access.2.2)
  | award source n => exact witness.2 source () n law
  | bookAward result =>
    have eq : amount = h.record.accrued a.cut.day := witness.2 .record () _ rfl
    exact law.trans ((amountByBook_correct h a.cut.day a.knownThrough days).trans (congrArg Except.ok eq.symm))

theorem delivery_outcome_unique [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (a : Assessment (DeliveryHistory K P A) Unit) (x y : DeliveryOutcome A)
    (hx : Composition.Witness (deliveryModel K P A) a x)
    (hy : Composition.Witness (deliveryModel K P A) a y) : x = y := by
  have demand : x.demand = y.demand :=
    funext fun p => propext ((hx.1.1 p).trans (hy.1.1 p).symm)
  have stock := hx.1.2.1.trans hy.1.2.1.symm
  have left : x.award = a.history.record.accrued a.cut.day := hx.2 () () (.award .record _) rfl
  have right : y.award = a.history.record.accrued a.cut.day := hy.2 () () (.award .record _) rfl
  have award := left.trans right.symm
  cases x
  cases y
  congr

/-- В день рассмотрения ещё не было предоставления. К позднейшему срезу
замена уже может быть зачислена. Предмет требования читается на первую
дату, остаток и начисление по судебному акту — на вторую. -/
theorem inaction_delivery_joint [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (a : Assessment (DeliveryHistory K P A) Unit) (valid : (deliveryModel K P A).admissible a)
    (due : PerformanceTerm.Term) (calendar : PerformanceTerm.Calendar)
    (limit : ChoiceTiming.Deadline .debtor) (w : PerformanceTerm.Window)
    (scheduled : due.schedule calendar a.history.hearing.asOf = .determined w)
    (boundary : a.history.due = w.last) (pending : a.history.main = .pending)
    (future : a.history.hearing.asOf < a.history.tender.offeredOn) :
    let h := a.history
    let choice : Assessment (ChoiceConsistency.Inaction A) Unit :=
      ⟨⟨h.terms,due,calendar,limit⟩,⟨h.hearing.asOf,0⟩,⟨h.hearing.asOf,0⟩,()⟩
    ∃ selected out, Composition.Witness (ChoiceConsistency.facultative A) choice selected ∧
      Composition.Witness (deliveryModel K P A) a out ∧
      (∀ p, out.demand p ↔ (selected = some p ∨ (h.hearing.asOf = w.last ∧ p = h.terms.main)) ∧
        ¬ ∃ src, h.hearing.excludesCoercion src) ∧
      (ScheduleBalance.book h.schedule false).remaining (Discharge.Target.ofRef h.schedule.ref)
        a.cut a.knownThrough = .ok out.remaining ∧ h.amountByBook a.cut.day a.knownThrough = .ok out.award := by
  intro h choice
  have same := valid.2.1
  rw [boundary,pending] at same
  obtain ⟨selected,_,cw,_,demand⟩ := facultative_inaction_hearing h.debtor h.creditor
    ⟨h.terms,due,calendar,limit⟩ (asCourt a) valid.1 h.agreementOn h.late w scheduled
    h.tender future same
  obtain ⟨out,ow⟩ := delivery_jointly_realizable a valid
  refine ⟨selected,out,cw,ow,?_,ow.2 () () (.balance _) rfl,ow.2 () () (.bookAward _) rfl⟩
  intro p
  have subject := ow.2 () () (.demand p (h.hearing.MayDemandInKind h.creditor h.debtor p)) Iff.rfl
  exact subject.symm.trans (demand p)

private def delivery : Facultative (Content String) :=
  ⟨.perform "передать станок",.perform "передать запасной станок",by decide⟩

private def deliveryCase (main : PerformanceHistory) (credit : Bool) : Case String String :=
  let tender : SubstituteTender (Content String) :=
    ⟨delivery.substitute,12,if credit then some 15 else none,by
      intro d h; cases credit <;> simp_all <;> omega⟩
  ⟨datedMain "продавец" "покупатель" delivery 1 5 true main tender,
    10,⟨True,False,False⟩,fun _ => False,True⟩

private def deliveryAward (c : Case String String) (openAtHearing : c.BasisForOrder)
    (request : c.penaltyRequestedByCreditor) (date : c.asOf = 10) : CourtRecord c :=
  .periodicAward openAtHearing request 10 (by rw [date]; decide) 2 (by decide)

theorem substitute_award_examples :
    ∃ (offered : CourtRecord (deliveryCase .pending false))
      (credited : CourtRecord (deliveryCase .pending true))
      (originalFirst : CourtRecord (deliveryCase (.fulfilled ⟨13,true⟩) true)),
      offered.accrued 20 = 20 ∧ credited.accrued 14 = 8 ∧ credited.accrued 20 = 10 ∧
        originalFirst.accrued 20 = 6 := by
  refine ⟨deliveryAward _ ?_ trivial rfl,deliveryAward _ ?_ trivial rfl,
    deliveryAward _ ?_ trivial rfl,rfl,rfl,rfl,rfl⟩
  all_goals exact ⟨⟨⟨by decide,by first | trivial | exact (by decide : 10 < 15) | exact (by decide : 10 < 13)⟩,fun ⟨_,h⟩ => h⟩,trivial,fun h => h.1⟩

private def deliveryBalance (main : PerformanceHistory) (credit : Bool) (cut : Surety.Moment) :=
  let d := (deliveryCase main credit).obligation
  let s := Delay.Schedule.ofDatedDuty "продажа" "передача" "просрочка" d ⟨1,0⟩ ⟨20,24⟩
  (ScheduleBalance.book s false).remaining (Discharge.Target.ofRef s.ref) cut ⟨20,24⟩

theorem delivery_posting_examples :
    deliveryBalance .pending true ⟨15,23⟩ = .ok 1 ∧
    deliveryBalance .pending true ⟨15,24⟩ = .ok 0 ∧
    deliveryBalance .pending false ⟨15,24⟩ = .ok 1 ∧
    deliveryBalance (.fulfilled ⟨13,true⟩) true ⟨13,24⟩ = .ok 0 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def creditedDelivery : Assessment (DeliveryHistory String String String) Unit :=
  let c := deliveryCase .pending true
  let record := deliveryAward c
    ⟨⟨⟨by decide,by exact (by decide : 10 < 15)⟩,fun ⟨_,h⟩ => h⟩,trivial,fun h => h.1⟩ trivial rfl
  let h : DeliveryHistory String String String := {
    hearing := c, record := record, debtor := "продавец", creditor := "покупатель",
    terms := delivery, agreementOn := 1, due := 5, late := true, main := .pending,
    tender := ⟨delivery.substitute,12,some 15,by intro d eq; cases eq; decide⟩,
    contract := "продажа", duty := "передача", episode := "просрочка",
    opens := ⟨1,0⟩, horizon := ⟨20,24⟩, order := 24 }
  ⟨h,⟨20,24⟩,⟨20,24⟩,()⟩

private theorem creditedDelivery_valid : (deliveryModel String String String).admissible creditedDelivery := by
    refine ⟨⟨by decide,by decide⟩,rfl,⟨by decide,by decide,by decide⟩,?_⟩
    intro day lo hi
    change 10 ≤ day at lo
    change day < 20 at hi
    simp [creditedDelivery,inBook,Surety.Moment.before] <;> omega

theorem credited_delivery_witness :
    ∃ o, Composition.Witness (deliveryModel String String String) creditedDelivery o ∧
      o.demand delivery.main ∧ ¬ o.demand delivery.substitute ∧ o.remaining = 0 ∧ o.award = 10 := by
  obtain ⟨o,w⟩ := delivery_jointly_realizable creditedDelivery creditedDelivery_valid
  refine ⟨o,w,?_,?_,w.1.2.1,w.2 () () (.award .record 10) rfl⟩
  · apply (w.1.1 delivery.main).mpr
    exact ⟨rfl,⟨by decide,trivial⟩,fun bad => (by decide : ¬12 ≤ 10) bad.1.1,fun ⟨_,bad⟩ => bad⟩
  · exact fun claim => delivery.distinct ((w.1.1 delivery.substitute).mp claim).1.symm

private def deliveryTerm : PerformanceTerm.Term := .fixed ⟨5,5,by decide⟩

example :
    let choice : Assessment (ChoiceConsistency.Inaction String) Unit :=
      ⟨⟨delivery,deliveryTerm,{},.byPerformanceTerm deliveryTerm⟩,⟨10,0⟩,⟨10,0⟩,()⟩
    Composition.Witness (ChoiceConsistency.facultative String) choice (some delivery.main) ∧
      ∃ out, Composition.Witness (deliveryModel String String String) creditedDelivery out ∧
        out.demand delivery.main ∧ ¬ out.demand delivery.substitute ∧ out.remaining = 0 ∧ out.award = 10 := by
  obtain ⟨selected,out,cw,ow,claims,_,_⟩ := inaction_delivery_joint creditedDelivery creditedDelivery_valid
    deliveryTerm {} (.byPerformanceTerm deliveryTerm) ⟨5,5,by decide⟩ rfl rfl rfl (by decide)
  obtain ⟨other,hw,main,noSub,stock,award⟩ := credited_delivery_witness
  cases delivery_outcome_unique _ other out hw ow
  rcases ((claims delivery.main).mp main).1 with picked | boundary
  · rw [picked] at cw
    exact ⟨cw,_,ow,main,noSub,stock,award⟩
  · exact False.elim ((by decide : ¬ 10 = 5) boundary.1)

/-- Дело об убытках от просрочки. Обе оценки используют тот же договор,
обязанность, эпизод и стороны. На начало просрочки обязанность открыта. -/
structure DeliveryLossHistory (K P A : Type) where
  delivery : DeliveryHistory K P A
  loss : FullDamagesConsistency.History K P
  sameEpisode : loss.file.ref = delivery.schedule.ref
  opened : delivery.schedule.ref.occurred.before delivery.opens = false
  outstanding : delivery.stock delivery.schedule.ref.occurred = 1

private def deliveryProjection : Projection (DeliveryLossHistory K P A) Unit (DeliveryHistory K P A) Unit :=
  ⟨DeliveryLossHistory.delivery,id⟩

private def lossProjection : Projection (DeliveryLossHistory K P A) Unit (FullDamagesConsistency.History K P) Unit :=
  ⟨DeliveryLossHistory.loss,id⟩

/-- Итог книги начислений и остаток убытков читаются на одном срезе.
Остаток после выплат по судебному акту вычисляется в CourtPayment.settle. -/
private def amountsAgree [DecidableEq K] [DecidableEq P]
    (a : Assessment (DeliveryLossHistory K P A) Unit) (d : DeliveryOutcome A) (loss : Damages.Loss × Nat) :=
  let h := a.history
  ∃ result, h.loss.file.award (some ⟨h.delivery.schedule.ref,.liable⟩) a.cut a.knownThrough Prod.mk = .ok result ∧
    h.delivery.amountByBook a.cut.day a.knownThrough = .ok d.award ∧ result.damages = loss.2 ∧
    result.damagesDuty = Money.paymentDuty h.delivery.debtor h.delivery.creditor
      (Prod.mk h.loss.file.market.currency) loss.2 ∧
    (BothMonetaryGrounds h.delivery.record a.cut.day (0 < result.damages) ↔ 0 < d.award ∧ 0 < loss.2)

def deliveryLossModel (K P A : Type) [DecidableEq K] [DecidableEq P] [DecidableEq A] :=
  Composition.model (deliveryModel K P A) (FullDamagesConsistency.model K P (K × Nat))
    deliveryProjection lossProjection amountsAgree

theorem delivery_loss_jointly_realizable [DecidableEq K] [DecidableEq P] [DecidableEq A] :
    JointlyRealizable (deliveryLossModel K P A) := by
  apply (Composition.joint_iff ..).mpr
  intro a hd hl
  obtain ⟨d,wd⟩ := delivery_jointly_realizable (deliveryProjection a) hd
  obtain ⟨loss,wl⟩ := FullDamagesConsistency.damages_realizable (A := K × Nat) (lossProjection a) hl
  refine ⟨d,loss,wd,wl,?_⟩
  let h := a.history
  have book : h.delivery.amountByBook a.cut.day a.knownThrough = .ok d.award :=
    wd.2 () () (.bookAward _) rfl
  have accrued : d.award = h.delivery.record.accrued a.cut.day := wd.2 () () (.award .record _) rfl
  obtain ⟨result,report,balance,_⟩ := wl.2 () Prod.mk (.award _) rfl
  refine ⟨result,?_,book,balance,?_,?_⟩
  · change h.loss.file.award (some ⟨h.delivery.schedule.ref,.liable⟩) _ _ Prod.mk = _
    rw [← h.sameEpisode]
    exact report
  · have duty := FullDamagesConsistency.damages_duty_for_balance h.loss a.cut a.knownThrough
      Prod.mk hl result report
    have same := hd.2.1
    change h.delivery.hearing.obligation = _ at same
    rw [h.sameEpisode,balance] at duty
    simpa [DeliveryHistory.schedule,Delay.Schedule.ofDatedDuty,same,datedMain] using duty
  · change (0 < h.delivery.record.accrued a.cut.day ∧ 0 < result.damages) ↔ _
    rw [← accrued,balance]

theorem delivery_loss_outcome_unique [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (a : Assessment (DeliveryLossHistory K P A) Unit) (x y : DeliveryOutcome A × (Damages.Loss × Nat))
    (hx : Composition.Witness (deliveryLossModel K P A) a x)
    (hy : Composition.Witness (deliveryLossModel K P A) a y) : x = y := by
  obtain ⟨dx,lx,_⟩ := (Composition.witness_iff ..).mp hx
  obtain ⟨dy,ly,_⟩ := (Composition.witness_iff ..).mp hy
  apply Prod.ext (delivery_outcome_unique _ _ _ dx dy)
  apply Prod.ext (lx.1.1.trans ly.1.1.symm)
  exact (lx.2 () Prod.mk (.balance _) rfl).symm.trans (ly.2 () Prod.mk (.balance _) rfl)

theorem delivery_loss_after_court_payments [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (a : Assessment (DeliveryLossHistory K P A) Unit) (judgment : K)
    (valid : (deliveryLossModel K P A).admissible a)
    (allocated : CourtPayment.supportedCredits a.history.delivery.record a.history.loss.entries judgment a.cut = true) :
    let h := a.history
    ∃ o b, Composition.Witness (deliveryLossModel K P A) a o ∧
      CourtPayment.settle h.delivery.record h.delivery.schedule.ref judgment h.loss.file.market.currency
        h.loss.file a.cut a.knownThrough = .ok b ∧
      b.accrued = o.1.award ∧ b.credited = Damages.sumCredits h.loss.entries (.paidCourtAward judgment) ∧
      b.unpaid + b.credited = o.1.award ∧
      b.duty = Money.paymentDuty h.delivery.debtor h.delivery.creditor (Prod.mk h.loss.file.market.currency) b.unpaid := by
  let h := a.history
  obtain ⟨o,w⟩ := delivery_loss_jointly_realizable a valid
  obtain ⟨wd,_,_⟩ := (Composition.witness_iff ..).mp w
  have observed : o.1.award = h.delivery.record.accrued a.cut.day := wd.2 () () (.award .record _) rfl
  have courtValid := valid.1.1
  obtain ⟨clock,hearing⟩ := courtValid
  change a.knownThrough.before a.cut = false at clock
  change h.delivery.hearing.asOf ≤ a.cut.day at hearing
  obtain ⟨complete,entries⟩ := FullDamagesConsistency.file_evidence (lossProjection a) valid.2
  change h.loss.file.completeThrough.before a.cut = false at complete
  change h.loss.file.entries a.cut a.knownThrough = .ok h.loss.entries at entries
  change CourtPayment.supportedCredits h.delivery.record h.loss.entries judgment a.cut = true at allocated
  have limits := allocated
  simp only [CourtPayment.supportedCredits,Bool.and_eq_true,decide_eq_true_eq] at limits
  have cap := limits.1
  have same := valid.1.2.1
  change h.delivery.hearing.obligation = _ at same
  let paid := Damages.sumCredits h.loss.entries (.paidCourtAward judgment)
  let gross := h.delivery.record.accrued a.cut.day
  let b : CourtPayment.Balance P K := ⟨gross,paid,gross-paid,
    Money.paymentDuty h.delivery.debtor h.delivery.creditor (Prod.mk h.loss.file.market.currency) (gross-paid)⟩
  refine ⟨o,b,w,?_,observed.symm,rfl,?_,rfl⟩
  · change CourtPayment.settle h.delivery.record h.delivery.schedule.ref judgment _ h.loss.file _ _ = _
    have refEq : (h.delivery.schedule.ref != h.loss.file.ref) = false := by simp [h.sameEpisode]
    have db : h.delivery.schedule.ref.debtor = h.delivery.hearing.obligation.duty.debtor := rfl
    have cr : h.delivery.schedule.ref.creditor = h.delivery.hearing.obligation.duty.creditor := rfl
    simp [CourtPayment.settle,refEq,clock,Nat.not_lt.mpr hearing,complete,entries,allocated,
      Except.mapError,bind,Except.bind,pure,Except.pure,b,gross,paid,
      db,cr,same,datedMain]
    rfl
  · change gross-paid+paid = _
    change paid ≤ gross at cap
    omega

private abbrev Settlement (K P : Type) := Except (CourtPayment.Issue K) (CourtPayment.Balance P K)

private def readSettlement [DecidableEq K] [DecidableEq P]
    (a : Assessment (DeliveryLossHistory K P A) Unit) (judgment : K) :=
  let h := a.history
  CourtPayment.settle h.delivery.record h.delivery.schedule.ref judgment h.loss.file.market.currency
    h.loss.file a.cut a.knownThrough

private def supportedSettlement [DecidableEq K] (a : Assessment (DeliveryLossHistory K P A) Unit) (judgment : K) :=
  CourtPayment.supportedCredits a.history.delivery.record a.history.loss.entries judgment a.cut

private def settlesTo [DecidableEq K] (a : Assessment (DeliveryLossHistory K P A) Unit) (judgment : K)
    (gross : Nat) (result : Settlement K P) : Prop :=
  let h := a.history
  match result with
  | .error e => supportedSettlement a judgment = false ∧ e = .exceedsAccrued a.cut
  | .ok b => supportedSettlement a judgment = true ∧ b.accrued = gross ∧
    b.credited = Damages.sumCredits h.loss.entries (.paidCourtAward judgment) ∧
    b.unpaid + b.credited = gross ∧ b.duty = Money.paymentDuty h.delivery.debtor h.delivery.creditor
      (Prod.mk h.loss.file.market.currency) b.unpaid

private def settlementModel (K P A : Type) [DecidableEq K] [DecidableEq P] (judgment : K) :
    Model (DeliveryLossHistory K P A) Unit Unit Unit (Settlement K P) (Settlement K P) where
  admissible _ := True
  possible a := settlesTo a judgment (a.history.delivery.record.accrued a.cut.day)
  derives a _ _ result := result = readSettlement a judgment
  satisfies o _ result := o = result
  gap a _ := supportedSettlement a judgment = false

def settledDeliveryModel (K P A : Type) [DecidableEq K] [DecidableEq P] [DecidableEq A] (judgment : K) :=
  Composition.model (deliveryLossModel K P A) (settlementModel K P A judgment)
    Projection.identity Projection.identity (fun a o b => settlesTo a judgment o.1.award b)

private theorem excess_result [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (a : Assessment (DeliveryLossHistory K P A) Unit) (judgment : K)
    (valid : (deliveryLossModel K P A).admissible a) (over : supportedSettlement a judgment = false) :
    readSettlement a judgment = .error (.exceedsAccrued a.cut) := by
  let h := a.history
  obtain ⟨clock,hearing⟩ := valid.1.1
  obtain ⟨complete,entries⟩ := FullDamagesConsistency.file_evidence (lossProjection a) valid.2
  change a.knownThrough.before a.cut = false at clock
  change h.delivery.hearing.asOf ≤ a.cut.day at hearing
  change h.loss.file.completeThrough.before a.cut = false at complete
  change h.loss.file.entries a.cut a.knownThrough = .ok h.loss.entries at entries
  change CourtPayment.supportedCredits h.delivery.record h.loss.entries judgment a.cut = false at over
  change CourtPayment.settle h.delivery.record h.delivery.schedule.ref judgment _ h.loss.file _ _ = _
  have scope : (h.delivery.schedule.ref != h.loss.file.ref) = false := by simp [h.sameEpisode]
  simp [CourtPayment.settle,scope,clock,Nat.not_lt.mpr hearing,complete,entries,over,
    h.sameEpisode,Delay.Schedule.ofDatedDuty,DeliveryHistory.schedule,pure,Except.pure,bind,Except.bind,Except.mapError,throw,MonadExceptOf.throw]

theorem settled_delivery_realizable [DecidableEq K] [DecidableEq P] [DecidableEq A] (judgment : K) :
    JointlyRealizable (settledDeliveryModel K P A judgment) := by
  apply (Composition.joint_iff ..).mpr
  intro a valid _
  change (deliveryLossModel K P A).admissible a at valid
  suffices common : ∃ o b, Composition.Witness (deliveryLossModel K P A) a o ∧
      readSettlement a judgment = b ∧ settlesTo a judgment o.1.award b by
    obtain ⟨o,b,w,run,ok⟩ := common
    have observed : o.1.award = a.history.delivery.record.accrued a.cut.day :=
      w.2 (.inl ()) (.inl ()) (.inl (.award .record _)) rfl
    exact ⟨o,b,w,⟨by simpa only [observed] using ok,fun _ _ result law => run.symm.trans law.symm⟩,ok⟩
  cases h : supportedSettlement a judgment with
  | true =>
    obtain ⟨o,b,w,run,gross,paid,remaining,duty⟩ := delivery_loss_after_court_payments a judgment valid h
    exact ⟨o,.ok b,w,run,h,gross,paid,remaining,duty⟩
  | false =>
    obtain ⟨o,w⟩ := delivery_loss_jointly_realizable a valid
    exact ⟨o,.error (.exceedsAccrued a.cut),w,excess_result a judgment valid h,h,rfl⟩

theorem settled_domain [DecidableEq K] [DecidableEq P] [DecidableEq A] (judgment : K)
    (a : Assessment (DeliveryLossHistory K P A) Unit) :
    (settledDeliveryModel K P A judgment).admissible a ↔ (deliveryLossModel K P A).admissible a := by
  exact ⟨And.left,fun valid => ⟨valid,trivial⟩⟩

theorem court_payment_gap_iff [DecidableEq K] [DecidableEq P] [DecidableEq A] (judgment : K)
    (a : Assessment (DeliveryLossHistory K P A) Unit) :
    let rows := a.history.loss.entries
    let record := a.history.delivery.record
    (settledDeliveryModel K P A judgment).gap a (.inr ()) ↔
      record.accrued a.cut.day < Damages.sumCredits rows (.paidCourtAward judgment) ∨
      ∃ r ∈ rows, r.credit = .paidCourtAward judgment ∧ record.accrued r.when.day <
        CourtPayment.paidThrough rows judgment r.when := CourtPayment.excess_iff ..

theorem settled_delivery_unique [DecidableEq K] [DecidableEq P] [DecidableEq A] (judgment : K)
    (a : Assessment (DeliveryLossHistory K P A) Unit) (x y)
    (hx : Composition.Witness (settledDeliveryModel K P A judgment) a x)
    (hy : Composition.Witness (settledDeliveryModel K P A judgment) a y) : x = y := by
  obtain ⟨dx,sx,_⟩ := (Composition.witness_iff ..).mp hx
  obtain ⟨dy,sy,_⟩ := (Composition.witness_iff ..).mp hy
  exact Prod.ext (delivery_loss_outcome_unique _ _ _ dx dy)
    ((sx.2 () () _ rfl).trans (sy.2 () () _ rfl).symm)

/-- При одном деле о передаче вещи разные версии денежных документов
допускают общий предмет требования, остаток обязанности и начисление.
Расчёт убытков и зачтённых платежей использует документы каждой версии. -/
theorem inaction_settlement_versions [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (deliveryCase : Assessment (DeliveryHistory K P A) Unit)
    (valid : (deliveryModel K P A).admissible deliveryCase)
    (due : PerformanceTerm.Term) (calendar : PerformanceTerm.Calendar)
    (limit : ChoiceTiming.Deadline .debtor) (w : PerformanceTerm.Window)
    (scheduled : due.schedule calendar deliveryCase.history.hearing.asOf = .determined w)
    (boundary : deliveryCase.history.due = w.last) (pending : deliveryCase.history.main = .pending)
    (future : deliveryCase.history.hearing.asOf < deliveryCase.history.tender.offeredOn)
    (files : I → Assessment (DeliveryLossHistory K P A) Unit) (judgment : K)
    (same : ∀ i, deliveryProjection (files i) = deliveryCase)
    (admitted : ∀ i, (deliveryLossModel K P A).admissible (files i)) :
    let h := deliveryCase.history
    let choice : Assessment (ChoiceConsistency.Inaction A) Unit :=
      ⟨⟨h.terms,due,calendar,limit⟩,⟨h.hearing.asOf,0⟩,⟨h.hearing.asOf,0⟩,()⟩
    ∃ selected out, Composition.Witness (ChoiceConsistency.facultative A) choice selected ∧
      Composition.Witness (deliveryModel K P A) deliveryCase out ∧
      (∀ p, out.demand p ↔ (selected = some p ∨ (h.hearing.asOf = w.last ∧ p = h.terms.main)) ∧
        ¬ ∃ src, h.hearing.excludesCoercion src) ∧
      ∀ i, ∃ loss payment, Composition.Witness (settledDeliveryModel K P A judgment)
        (files i) ((out,loss),payment) ∧ payment = readSettlement (files i) judgment := by
  intro h choice
  obtain ⟨selected,out,cw,ow,claims,_,_⟩ := inaction_delivery_joint deliveryCase valid due calendar limit w
    scheduled boundary pending future
  refine ⟨selected,out,cw,ow,claims,?_⟩
  intro i
  obtain ⟨⟨⟨other,loss⟩,payment⟩,sw⟩ := settled_delivery_realizable judgment (files i)
    ((settled_domain ..).mpr (admitted i))
  obtain ⟨base,paid,_⟩ := (Composition.witness_iff ..).mp sw
  obtain ⟨dw,_,_⟩ := (Composition.witness_iff ..).mp base
  change Composition.Witness (deliveryModel K P A) (deliveryProjection (files i)) other at dw
  rw [same i] at dw
  cases delivery_outcome_unique _ other out dw ow
  exact ⟨loss,payment,sw,paid.2 () () _ rfl⟩

private def deliveryLossExample (paid : Nat) : Assessment (DeliveryLossHistory String String String) Unit :=
  let d := creditedDelivery.history
  let ref := d.schedule.ref
  let known := creditedDelivery.knownThrough
  let yes := ClaimTransfer.Statutory.Evidence.decided true known
  let receipt : Damages.Receipt String String := ⟨ref,"возмещение","рубль",known,known,.paidDamages,paid⟩
  let trading : Damages.Trading := ⟨13,4,0,0⟩
  let file : Damages.File String String := {
    ref, market := {place := "склад", currency := "рубль"}, completeThrough := known
    heads := [⟨"аренда станка",ref.occurred,yes,.actual (.established 30 known)⟩,
      ⟨"простой",ref.occurred,yes,.profit yes trading⟩]
    infringerIncome := some ⟨ref.occurred,yes,.established 0 known⟩
    receipts := [receipt] }
  ⟨⟨d,⟨file,"аренда станка","простой",30,trading,0,[receipt]⟩,rfl,rfl,rfl⟩,
    creditedDelivery.cut,known,()⟩

theorem credited_delivery_with_damages (fullyPaid : Bool) :
    let paid := if fullyPaid then 39 else 9
    ∃ o, Composition.Witness (deliveryLossModel String String String) (deliveryLossExample paid) o ∧
      o.1.demand delivery.main ∧ o.1.remaining = 0 ∧ o.1.award = 10 ∧ o.2.2 = 39-paid := by
  let a := deliveryLossExample (if fullyPaid then 39 else 9)
  have valid : (deliveryLossModel String String String).admissible a := by
    refine ⟨creditedDelivery_valid,?_⟩
    cases fullyPaid <;> exact ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨o,w⟩ := delivery_loss_jointly_realizable a valid
  refine ⟨o,w,?_,w.1.1.2.1,?_,?_⟩
  · apply (w.1.1.1 delivery.main).mpr
    exact ⟨rfl,⟨(by decide : 5 ≤ 10),trivial⟩,fun bad => (by decide : ¬12 ≤ 10) bad.1.1,fun ⟨_,bad⟩ => bad⟩
  · exact w.2 (.inl ()) (.inl ()) (.inl (.award .record 10)) rfl
  · cases fullyPaid <;> exact (w.2 (.inr ()) (.inr Prod.mk) (.inr (.balance _)) rfl).symm

private def awardReceipt (id judgment : String) (day amount : Nat) : Damages.Receipt String String :=
  ⟨creditedDelivery.history.schedule.ref,id,"рубль",⟨day,24⟩,⟨day,24⟩,.paidCourtAward judgment,amount⟩

private def withAwardReceipts (rows : List (Damages.Receipt String String)) :=
  let a := deliveryLossExample 9
  let loss := a.history.loss
  let file := {loss.file with receipts := rows ++ loss.file.receipts}
  {a with history := {a.history with loss := {loss with file := file}}}

private def courtPaymentExample (rows : List (Damages.Receipt String String)) :=
  let a := withAwardReceipts rows
  let d := a.history.delivery
  CourtPayment.settle d.record d.schedule.ref "акт 1" "рубль" a.history.loss.file a.cut a.knownThrough

theorem court_receipts_checks :
    let first := awardReceipt "платёж 1" "акт 1" 12 4
    let other := awardReceipt "платёж 2" "акт 2" 15 6
    let last := awardReceipt "платёж 3" "акт 1" 15 6
    (courtPaymentExample [other,first,first]).map (fun b => (b.accrued,b.credited,b.unpaid)) = .ok (10,4,6) ∧
    (courtPaymentExample [last,first]).map (·.duty) = .ok none ∧
    courtPaymentExample [awardReceipt "ранний" "акт 1" 11 4] = .error (.exceedsAccrued ⟨20,24⟩) ∧
    courtPaymentExample [{other with id := first.id},first] = .error (.file (.conflictingEntry first.id)) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Та же квитанция присутствует в общем деле об исполнении и убытках. -/
def partialCourtCase : Assessment (DeliveryLossHistory String String String) Unit :=
    let row := awardReceipt "платёж 1" "акт 1" 12 4
    let base := withAwardReceipts [row,row]
    let h := base.history
    {base with history := {h with loss := {h.loss with entries := h.loss.entries ++ [row]}}}

theorem partial_court_payment_witness :
    let a := partialCourtCase
    let row := awardReceipt "платёж 1" "акт 1" 12 4
    ∃ o b, Composition.Witness (deliveryLossModel String String String) a o ∧
      courtPaymentExample [row,row] = .ok b ∧ o.1.remaining = 0 ∧ o.2.2 = 30 ∧
      b.accrued = 10 ∧ b.credited = 4 ∧ b.unpaid = 6 := by
  dsimp only
  apply Exists.elim (delivery_loss_after_court_payments partialCourtCase "акт 1" ?_ (by rfl))
  · intro o result
    obtain ⟨b,w,run,_,_,_,_⟩ := result
    have actual : courtPaymentExample [awardReceipt "платёж 1" "акт 1" 12 4,awardReceipt "платёж 1" "акт 1" 12 4] =
        .ok b := run
    have answer : b.accrued = 10 ∧ b.credited = 4 ∧ b.unpaid = 6 := by
      cases actual
      exact ⟨rfl,rfl,rfl⟩
    exact ⟨o,b,w,actual,w.1.1.2.1,(w.2 (.inr ()) (.inr Prod.mk) (.inr (.balance 30)) rfl).symm,answer⟩
  · exact ⟨creditedDelivery_valid,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def earlyCourtCase : Assessment (DeliveryLossHistory String String String) Unit :=
  let row := awardReceipt "ранний" "акт 1" 11 4
  let base := withAwardReceipts [row]
  let h := base.history
  {base with history := {h with loss := {h.loss with entries := h.loss.entries ++ [row]}}}

theorem early_payment_preserves_other_findings :
    let m := settledDeliveryModel String String String "акт 1"
    m.gap earlyCourtCase (.inr ()) ∧
    ∃ o, Composition.Witness m earlyCourtCase o ∧ o.1.1.demand delivery.main ∧
      o.1.1.remaining = 0 ∧ o.1.1.award = 10 ∧ o.1.2.2 = 30 ∧
      o.2 = .error (.exceedsAccrued ⟨20,24⟩) := by
  refine ⟨rfl,?_⟩
  have valid : (deliveryLossModel String String String).admissible earlyCourtCase :=
    ⟨creditedDelivery_valid,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨o,w⟩ := settled_delivery_realizable "акт 1" earlyCourtCase ((settled_domain ..).mpr valid)
  obtain ⟨base,paid,_⟩ := (Composition.witness_iff ..).mp w
  refine ⟨o,w,?_,base.1.1.2.1,base.2 (.inl ()) (.inl ()) (.inl (.award .record 10)) rfl,
    (base.2 (.inr ()) (.inr Prod.mk) (.inr (.balance 30)) rfl).symm,paid.2 () () _ rfl⟩
  apply (base.1.1.1 delivery.main).mpr
  exact ⟨rfl,⟨by decide,trivial⟩,fun bad => (by decide : ¬12 ≤ 10) bad.1.1,fun ⟨_,bad⟩ => bad⟩

example :
    let m := settledDeliveryModel String String String "акт 1"
    ∃ out loss₁ loss₂ b, Composition.Witness m partialCourtCase ((out,loss₁),.ok b) ∧
      Composition.Witness m earlyCourtCase ((out,loss₂),.error (.exceedsAccrued ⟨20,24⟩)) ∧
      out.demand delivery.main ∧ out.remaining = 0 ∧ out.award = 10 ∧
      loss₁.2 = 30 ∧ loss₂.2 = 30 ∧ b.unpaid = 6 := by
  let files := fun (early : Bool) => if early then earlyCourtCase else partialCourtCase
  have admitted (i : Bool) : (deliveryLossModel String String String).admissible (files i) := by
    cases i <;> exact ⟨creditedDelivery_valid,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨_,out,_,_,_,versions⟩ := inaction_settlement_versions creditedDelivery creditedDelivery_valid
    deliveryTerm {} (.byPerformanceTerm deliveryTerm) ⟨5,5,by decide⟩ rfl rfl rfl (by decide)
    files "акт 1" (by intro i; cases i <;> rfl) admitted
  obtain ⟨l₁,_,w₁,rfl⟩ := versions false
  obtain ⟨l₂,_,w₂,rfl⟩ := versions true
  obtain ⟨_,o,known,main,stock,gross,loss,_⟩ := early_payment_preserves_other_findings
  have eq := settled_delivery_unique "акт 1" earlyCourtCase _ _ known w₂
  cases eq
  obtain ⟨base,_,_⟩ := (Composition.witness_iff ..).mp w₁
  exact ⟨out,l₁,l₂,_,w₁,w₂,main,stock,gross,
    (base.2 (.inr ()) (.inr Prod.mk) (.inr (.balance 30)) rfl).symm,loss,rfl⟩

open Damages.IndividualDelivery

structure CompetingHistory (K P A : Type) where
  caseFile : DeliveryLossHistory K P A
  pair : PriorityPair K P A
  sameHearing : pair.first.matter.performance = caseFile.delivery.hearing
  sameFile : pair.first.matter.file = caseFile.loss.file

private def caseProjection : Projection (CompetingHistory K P A) Unit (DeliveryLossHistory K P A) Unit :=
  ⟨CompetingHistory.caseFile,id⟩

private def rankProjection : Projection (CompetingHistory K P A) Unit (PriorityPair K P A) Unit :=
  ⟨CompetingHistory.pair,id⟩

private def rankAgrees (a : Assessment (CompetingHistory K P A) Unit)
    (out : DeliveryOutcome A) (rank : P × (Bool → Prop)) :=
  let d := a.history.caseFile.delivery
  rank.1 = d.creditor ∧ ¬rank.2 false ∧
  (d.order ≤ a.cut.withinDay → (rank.2 true ↔ d.due ≤ a.cut.day ∧ out.remaining = 1 ∧
    ¬ ∃ src, d.hearing.excludesCoercion src)) ∧
  (d.hearing.asOf = a.cut.day → (rank.2 true ↔ out.demand d.terms.main))

def competingDeliveryModel (K P A : Type) [DecidableEq K] [DecidableEq P] [DecidableEq A] (judgment : K) :=
  Composition.model (settledDeliveryModel K P A judgment) (IndividualThingConsistency.model K P A)
    caseProjection rankProjection (fun a out rank => rankAgrees a out.1.1 rank)

theorem competing_delivery_realizable [DecidableEq K] [DecidableEq P] [DecidableEq A] (judgment : K) :
    JointlyRealizable (competingDeliveryModel K P A judgment) := by
  apply (Composition.joint_iff ..).mpr
  intro a vc vr
  let d := a.history.caseFile.delivery
  let pair := a.history.pair
  obtain ⟨out,w⟩ := settled_delivery_realizable judgment (caseProjection a) vc
  obtain ⟨rank,r⟩ := IndividualThingConsistency.thing_realizable (rankProjection a) vr
  obtain ⟨base,_,_⟩ := (Composition.witness_iff ..).mp w
  obtain ⟨deliveryW,_,_⟩ := (Composition.witness_iff ..).mp base
  have same := vc.1.1.2.1
  change d.hearing.obligation = datedMain d.debtor d.creditor d.terms d.agreementOn d.due d.late d.main d.tender at same
  have identity : pair.first.matter.file.ref.creditor = d.creditor := by
    rw [a.history.sameFile,a.history.caseFile.sameEpisode]
    change d.hearing.obligation.duty.creditor = d.creditor
    rw [same]
    rfl
  have priority := r.1.2.1
  change rank.2 true ↔ ({pair.first.matter.performance with asOf := a.cut.day}).MayDemandInKind _ _ _ at priority
  rw [a.history.sameHearing] at priority
  have openDuty : rank.2 true ↔ d.hearing.obligation.DueAndOutstanding a.cut.day ∧
      ¬ ∃ src, d.hearing.excludesCoercion src := by
    simpa [Case.MayDemandInKind,Case.BasisForCoercion,Obligation.MatchesClaim,d,rankProjection,Projection.apply,a.history.sameHearing] using priority
  refine ⟨out,rank,w,r,r.1.1.trans identity,r.1.2.2,?_,?_⟩
  · intro order
    have remaining : out.1.1.remaining = d.stock a.cut := deliveryW.1.2.1
    rw [openDuty,remaining]
    have due : d.hearing.obligation.dueDay = d.due := by rw [same]; rfl
    cases he : d.hearing.obligation.history with
    | pending => simp [DatedDuty.DueAndOutstanding,he,DeliveryHistory.stock,due]
    | fulfilled e =>
      simp [DatedDuty.DueAndOutstanding,he,DeliveryHistory.stock,due,Surety.Moment.before,Nat.not_lt.mpr order]
      by_cases later : a.cut.day < e.day <;> simp [later,and_assoc]
  · intro day
    have demand : d.hearing.MayDemandInKind d.creditor d.debtor d.terms.main ↔ out.1.1.demand d.terms.main :=
      deliveryW.2 () () (.demand _ _) Iff.rfl
    rw [← demand,openDuty,← day]
    simp [Case.MayDemandInKind,Case.BasisForCoercion,Obligation.MatchesClaim,same,datedMain]

theorem competing_delivery_unique [DecidableEq K] [DecidableEq P] [DecidableEq A] (judgment : K)
    (a : Assessment (CompetingHistory K P A) Unit) (x y)
    (hx : Composition.Witness (competingDeliveryModel K P A judgment) a x)
    (hy : Composition.Witness (competingDeliveryModel K P A judgment) a y) : x = y := by
  obtain ⟨sx,rx,_⟩ := (Composition.witness_iff ..).mp hx
  obtain ⟨sy,ry,_⟩ := (Composition.witness_iff ..).mp hy
  apply Prod.ext (settled_delivery_unique judgment _ _ _ sx sy)
  apply Prod.ext (rx.1.1.trans ry.1.1.symm)
  apply funext
  intro early
  apply propext
  cases early with
  | true => exact rx.1.2.1.trans ry.1.2.1.symm
  | false => exact ⟨fun h => (rx.1.2.2 h).elim,fun h => (ry.1.2.2 h).elim⟩

private def competingExample : Assessment (CompetingHistory String String String) Unit :=
  let row := awardReceipt "платёж 1" "акт 1" 12 4
  let base := withAwardReceipts [row]
  let h := {base.history with loss := {base.history.loss with entries := [row]}}
  let d := h.delivery
  let ref := h.loss.file.ref
  let known := base.knownThrough
  let first : Claim String String String := {
    thing := "станок № 8", right := .real .ownership, applicable := .decided true ⟨6,0⟩,
    arose := .interval ⟨1,0⟩ ⟨2,0⟩ ⟨14,0⟩, matter := {
      contract := ref.contract, principalDuty := ref.duty, performance := d.hearing,
      breach := ⟨ref,.liable⟩, failure := .total, understood := .pending, coversPerformance := .pending,
      file := h.loss.file, sanction := {ref,currency := "рубль",throughDay := 12,incident :=
        ⟨ref.duty,ref.debtor,ref.creditor,.contract,fun _ => none,fun _ => .liable⟩}}}
  let buyer := "второй покупатель"
  let otherRef := {ref with contract := "вторая продажа",creditor := buyer}
  let duty := d.hearing.obligation
  let otherMatter := {first.matter with
    contract := otherRef.contract, breach := ⟨otherRef,.liable⟩,
    performance := {d.hearing with obligation := {duty with duty := {duty.duty with creditor := buyer}}},
    file := {h.loss.file with ref := otherRef, receipts := []},sanction := {first.matter.sanction with
      ref := otherRef,incident := {first.matter.sanction.incident with creditor := buyer}}}
  let second := {first with arose := .interval ⟨3,0⟩ ⟨4,0⟩ ⟨16,0⟩, matter := otherMatter}
  let roster : Roster String String String := {
    thing := first.thing, debtor := ref.debtor,
    completeThrough := known, initial := .debtor, claims := [second,first]}
  let pair : PriorityPair String String String :=
    ⟨roster,first,second,fun _ _ => some "передать станок",⟨2,0⟩,⟨3,0⟩⟩
  ⟨⟨h,pair,rfl,rfl⟩,⟨12,24⟩,known,()⟩

private theorem competingExample_valid : (competingDeliveryModel String String String "акт 1").admissible competingExample := by
    refine ⟨⟨⟨⟨⟨by decide,by decide⟩,rfl,⟨by decide,by decide,by decide⟩,?_⟩,?_⟩,trivial⟩,?_⟩
    · intro day lo hi
      change 10 ≤ day at lo
      change day < 12 at hi
      change (Surety.Moment.mk day 24).before ⟨1,0⟩ = false ∧
        (Surety.Moment.mk 20 24).before ⟨day,24⟩ = false ∧ (Surety.Moment.mk 20 24).before ⟨day,24⟩ = false
      simp [Surety.Moment.before] <;> omega
    · exact ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨Or.inr rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,rfl,rfl,⟨⟨1,0⟩,⟨4,0⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
        ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl,rfl⟩

theorem competing_buyers_with_court_payment :
    ∃ o, Composition.Witness (competingDeliveryModel String String String "акт 1") competingExample o ∧
      o.2.1 = "покупатель" ∧ o.2.2 true ∧ ¬o.2.2 false ∧
      o.1.1.1.remaining = 1 ∧ o.1.1.1.award = 4 ∧ o.1.1.2.2 = 39 ∧
      (o.1.2.map CourtPayment.Balance.unpaid) = .ok 0 := by
  obtain ⟨o,w⟩ := competing_delivery_realizable "акт 1" competingExample competingExample_valid
  obtain ⟨settled,_,link⟩ := (Composition.witness_iff ..).mp w
  obtain ⟨base,paid,_⟩ := (Composition.witness_iff ..).mp settled
  have stock : o.1.1.1.remaining = 1 := base.1.1.2.1
  refine ⟨o,w,link.1,(link.2.2.1 (by decide)).mpr ⟨by decide,stock,fun ⟨_,bad⟩ => bad⟩,
    link.2.1,stock,base.2 (.inl ()) (.inl ()) (.inl (.award .record 4)) rfl,
    (base.2 (.inr ()) (.inr Prod.mk) (.inr (.balance 39)) rfl).symm,?_⟩
  rw [paid.2 () () _ rfl]
  rfl

/-- Один срез владения, три момента исследования документов о возникновении
требований. До подтверждения второй границы обе версии очередности возможны. -/
theorem competing_dates_disclosed :
    let a := competingExample
    let p := a.history.pair
    let assess := fun c seen => p.roster.assess c p.give a.cut seen
    assess p.first.matter.file.ref ⟨12,24⟩ = .error (.proof p.roster.thing) ∧
    assess p.first.matter.file.ref ⟨14,0⟩ = .error (.proof p.roster.thing) ∧
    assess p.first.matter.file.ref ⟨16,0⟩ = .ok (.preferred none) ∧
    assess p.second.matter.file.ref ⟨16,0⟩ = .ok .anotherCreditor := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Открытая очередность относится к получению индивидуальной вещи.
На том же деле сохраняются прежние выводы по исполнению и денежным требованиям. -/
theorem overlapping_delivery_outcome [DecidableEq K] [DecidableEq P] [DecidableEq A] (judgment : K)
    (a : Assessment (CompetingHistory K P A) Unit)
    (delivery : (settledDeliveryModel K P A judgment).admissible (caseProjection a))
    (roster : (IndividualThingConsistency.openPriority K P A).admissible (rankProjection a)) :
    ∃ o rank, Composition.Witness (settledDeliveryModel K P A judgment) (caseProjection a) o ∧
      Composition.Witness (IndividualThingConsistency.openPriority K P A) (rankProjection a) rank ∧
      (∀ side, rank side = .priorityOpen) ∧
      (∀ p, o.1.1.demand p ↔ a.history.pair.first.matter.performance.MayDemandInKind
        a.history.caseFile.delivery.creditor a.history.caseFile.delivery.debtor p) := by
  obtain ⟨o,w⟩ := settled_delivery_realizable judgment _ delivery
  obtain ⟨rank,r⟩ := IndividualThingConsistency.open_priority_realizable _ roster
  obtain ⟨base,_,_⟩ := (Composition.witness_iff ..).mp w
  obtain ⟨d,_,_⟩ := (Composition.witness_iff ..).mp base
  refine ⟨o,rank,w,r,r.1,fun p => ?_⟩
  rw [a.history.sameHearing]
  exact (d.2 () () (.demand p _) Iff.rfl).symm

private def overlapExample : Assessment (CompetingHistory String String String) Unit :=
  let a := competingExample
  let p := a.history.pair
  let second := {p.second with arose := Origin.interval ⟨1,0⟩ ⟨4,0⟩ ⟨16,0⟩}
  let pair := {p with second, secondDate := ⟨1,0⟩, roster := {p.roster with claims := [second,p.first]}}
  {a with history := {a.history with pair := pair}}

private theorem overlapExample_supported :
    overlapExample.history.pair.overlapping overlapExample.cut overlapExample.knownThrough := by
  exact ⟨Or.inr rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,rfl,rfl,
    ⟨⟨1,0⟩,⟨4,0⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩

theorem open_priority_preserves_claims :
    let a := overlapExample
    ∃ o rank, Composition.Witness (settledDeliveryModel String String String "акт 1") (caseProjection a) o ∧
      Composition.Witness (IndividualThingConsistency.openPriority String String String) (rankProjection a) rank ∧
      rank true = .priorityOpen ∧ rank false = .priorityOpen ∧
      o.1.1.demand delivery.main ∧ o.1.1.remaining = 1 ∧ o.1.1.award = 4 ∧ o.1.2.2 = 39 := by
  have valid : (IndividualThingConsistency.openPriority String String String).admissible (rankProjection overlapExample) := by
    exact ⟨overlapExample_supported,rfl⟩
  obtain ⟨o,rank,w,r,openRanks,demand⟩ :=
    overlapping_delivery_outcome "акт 1" overlapExample competingExample_valid.1 valid
  obtain ⟨base,_,_⟩ := (Composition.witness_iff ..).mp w
  refine ⟨o,rank,w,r,openRanks true,openRanks false,(demand _).mpr ?_,base.1.1.2.1,
    base.2 (.inl ()) (.inl ()) (.inl (.award .record 4)) rfl,
    (base.2 (.inr ()) (.inr Prod.mk) (.inr (.balance 39)) rfl).symm⟩
  exact ⟨⟨rfl,rfl,rfl⟩,⟨by decide,(by decide : 10 < 15)⟩,fun ⟨_,bad⟩ => bad⟩

private def buyerFiling (c : Claim String String String) (kind : FilingKind) (day : Nat) :
    Filing String String :=
  let ref := c.matter.file.ref
  ⟨ref,ref.creditor,ref.debtor,kind,⟨day,12⟩,.decided true ⟨day,12⟩⟩

private def filedExample (firstKind : FilingKind) (firstDay : Nat) :
    Assessment (CompetingHistory String String String) Unit :=
  let a := overlapExample
  let p := a.history.pair
  let rows := [buyerFiling p.first firstKind firstDay,buyerFiling p.second .delivery 11]
  {a with history := {a.history with pair := {p with roster := {p.roster with filings := rows}}}}

theorem buyers_filing_order :
    let read := fun kind day =>
      let a := filedExample kind day
      let p := a.history.pair
      (p.roster.assess p.first.matter.file.ref p.give a.cut a.knownThrough,
       p.roster.assess p.second.matter.file.ref p.give a.cut a.knownThrough)
    read .delivery 10 = (.ok (.preferred none),.ok .anotherCreditor) ∧
    read .delivery 11 = (.ok .priorityOpen,.ok .priorityOpen) ∧
    read .delivery 12 = (.ok .anotherCreditor,.ok (.preferred none)) ∧
    read .damages 10 = (.ok .anotherCreditor,.ok (.preferred none)) ∧
    read .demandLetter 10 = (.ok .anotherCreditor,.ok (.preferred none)) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem second_buyers_suit_preserves_money :
    let a := filedExample .damages 10
    let f : IndividualThingConsistency.FilingHistory String String String :=
      ⟨a.history.pair,none,some ⟨11,12⟩⟩
    ∃ o rank, Composition.Witness (settledDeliveryModel String String String "акт 1") (caseProjection a) o ∧
      Composition.Witness (IndividualThingConsistency.filingsModel String String String)
        ⟨f,a.cut,a.knownThrough,()⟩ rank ∧
      ¬ (rank true).2 ∧ (rank false).2 ∧ o.1.1.remaining = 1 ∧ o.1.1.award = 4 ∧ o.1.2.2 = 39 := by
  let a := filedExample .damages 10
  let f : IndividualThingConsistency.FilingHistory String String String := ⟨a.history.pair,none,some ⟨11,12⟩⟩
  let snapshot : Assessment _ Unit := ⟨f,a.cut,a.knownThrough,()⟩
  have valid : (IndividualThingConsistency.filingsModel String String String).admissible snapshot := by
    exact ⟨overlapExample_supported,rfl,rfl⟩
  obtain ⟨o,w⟩ := settled_delivery_realizable "акт 1" (caseProjection a) competingExample_valid.1
  obtain ⟨rank,r⟩ := IndividualThingConsistency.filings_jointly_realizable snapshot valid
  obtain ⟨base,_,_⟩ := (Composition.witness_iff ..).mp w
  refine ⟨o,rank,w,r,?_,?_,base.1.1.2.1,base.2 (.inl ()) (.inl ()) (.inl (.award .record 4)) rfl,
    (base.2 (.inr ()) (.inr Prod.mk) (.inr (.balance 39)) rfl).symm⟩
  · intro claim
    obtain ⟨⟨holder,preferred⟩,_⟩ := (r.1 true).2.mp claim
    have denied : (rank true).1 = .anotherCreditor := (r.1 true).1
    rw [denied] at preferred
    contradiction
  · apply (r.1 false).2.mpr
    exact ⟨⟨none,(r.1 false).1⟩,⟨rfl,rfl,rfl⟩,⟨by decide,(by decide : 12 < 15)⟩,fun ⟨_,bad⟩ => bad⟩

/-- В том же деле сохраняется общий исход по исполнению и деньгам. Ответ по
вещи окончателен тогда и только тогда, когда обе квалификации спорного иска
дают одинаковые результаты для каждого кредитора. -/
theorem disputed_filing_resolutions [DecidableEq K] [DecidableEq P] [DecidableEq A] (judgment : K)
    (a : Assessment (CompetingHistory K P A) Unit)
    (valid : (settledDeliveryModel K P A judgment).admissible (caseProjection a))
    (overlap : a.history.pair.overlapping a.cut a.knownThrough) (possible confirmed : Surety.Moment)
    (first : a.history.pair.roster.firstFiling a.history.pair.first.matter.file.ref a.cut a.knownThrough =
      .ok (none,some possible))
    (second : a.history.pair.roster.firstFiling a.history.pair.second.matter.file.ref a.cut a.knownThrough =
      .ok (some confirmed,none)) :
    let p := a.history.pair
    let x := p.roster.assess p.first.matter.file.ref p.give a.cut a.knownThrough
    let y := p.roster.assess p.second.matter.file.ref p.give a.cut a.knownThrough
    ∃ o, Composition.Witness (settledDeliveryModel K P A judgment) (caseProjection a) o ∧
      ((x = .ok .anotherCreditor ∧ y = .ok (.preferred none)) ↔
        (filingPriority (P := P) (some possible) (some confirmed) = filingPriority none (some confirmed) ∧
         filingPriority (P := P) (some confirmed) (some possible) = filingPriority (some confirmed) none)) ∧
      (confirmed.before possible = false →
        x = .error (.proof p.roster.thing) ∧ y = .error (.proof p.roster.thing)) := by
  obtain ⟨o,w⟩ := settled_delivery_realizable judgment _ valid
  obtain ⟨x,y⟩ := a.history.pair.disputed_filing a.cut a.knownThrough overlap possible confirmed first second
  refine ⟨o,w,?_,fun late => by simpa [late] using And.intro x y⟩
  dsimp only
  rw [x,y]
  cases order : confirmed.before possible with
  | false => cases reverse : possible.before confirmed <;> simp [filingPriority,reverse,order]
  | true =>
    have reverse : possible.before confirmed = false := by simp [Surety.Moment.before] at order ⊢; omega
    simp [order,reverse,filingPriority]

private def disputedExample (day : Nat) (counts : ClaimTransfer.Statutory.Evidence) :=
  let a := overlapExample
  let p := a.history.pair
  let rows := [{buyerFiling p.first .delivery day with counts := counts},buyerFiling p.second .delivery 11]
  {a with history := {a.history with pair := {p with roster := {p.roster with filings := rows}}}}

theorem buyers_disputed_filing :
    let read := fun day evidence =>
      let a := disputedExample day evidence
      let p := a.history.pair
      (p.roster.assess p.first.matter.file.ref p.give a.cut a.knownThrough,
       p.roster.assess p.second.matter.file.ref p.give a.cut a.knownThrough)
    let yes := ClaimTransfer.Statutory.Evidence.decided true ⟨20,0⟩
    let no := ClaimTransfer.Statutory.Evidence.decided false ⟨20,0⟩
    let missing := Except.error (Damages.IndividualDelivery.Issue.proof "станок № 8")
    read 10 .pending = (missing,missing) ∧ read 10 yes = (.ok (.preferred none),.ok .anotherCreditor) ∧
    read 10 no = (.ok .anotherCreditor,.ok (.preferred none)) ∧
    read 11 .pending = (missing,missing) ∧ read 11 yes = (.ok .priorityOpen,.ok .priorityOpen) ∧
    read 11 no = (.ok .anotherCreditor,.ok (.preferred none)) ∧
    read 12 .pending = (.ok .anotherCreditor,.ok (.preferred none)) ∧
    read 12 yes = read 12 .pending ∧ read 12 no = read 12 .pending := by
  repeat' first | apply And.intro | rfl

theorem filing_register_checks :
    let a := overlapExample
    let p := a.history.pair
    let later := buyerFiling p.first .delivery 12
    let first := buyerFiling p.first .delivery 11
    let pending := {buyerFiling p.first .delivery 9 with counts := .pending}
    let bad := {first with counts := .decided true ⟨7,0⟩}
    let read := fun rows => ({p.roster with filings := rows}).firstFiling p.first.matter.file.ref a.cut a.knownThrough
    read [later,first,pending] = .ok (some ⟨11,12⟩,some ⟨9,12⟩) ∧
    read [pending,first,{bad with kind := .damages},later,pending,first] = read [later,first,pending] ∧
    read [later,first,bad] = .error .chronology ∧ read [bad,first,later] = .error .chronology := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Реконструкция для дела с любым числом претендентов. В день рассмотрения
получение вещи требует одновременно предпочтения в реестре и сохранения
притязания на основное предоставление в общем исходе по исполнению и деньгам. -/
theorem roster_delivery_outcome [DecidableEq K] [DecidableEq P] [DecidableEq A] (judgment : K)
    (a : Assessment (DeliveryLossHistory K P A) Unit)
    (valid : (settledDeliveryModel K P A judgment).admissible a) :
    ∃ o, Composition.Witness (settledDeliveryModel K P A judgment) a o ∧
      ∀ (r : Roster K P A) (c : Claim K P A) (give : Right → K → Option A),
      c.matter.performance = a.history.delivery.hearing →
      ∀ rows, IndividualThingConsistency.Reordering rows r.claims →
      let obtains := ({r with claims := rows}).MayObtain c give a.cut a.knownThrough
      let preferred := c ∈ r.claims ∧ ∃ h, r.assess c.matter.file.ref give a.cut a.knownThrough = .ok (.preferred h)
      let d := a.history.delivery
      (d.hearing.asOf = a.cut.day → (obtains ↔ preferred ∧ o.1.1.demand d.terms.main)) ∧
      (d.order ≤ a.cut.withinDay → (obtains ↔ preferred ∧ d.due ≤ a.cut.day ∧
        o.1.1.remaining = 1 ∧ ¬ ∃ src, d.hearing.excludesCoercion src)) ∧
      (c.matter.file = a.history.loss.file → ∃ award,
        c.matter.file.award (some ⟨c.matter.file.ref,.liable⟩) a.cut a.knownThrough Prod.mk = .ok award ∧
        award.damages = o.1.2.2 ∧ award.damagesDuty =
          Money.paymentDuty d.debtor d.creditor (Prod.mk c.matter.file.market.currency) o.1.2.2) := by
  obtain ⟨o,w⟩ := settled_delivery_realizable judgment a valid
  refine ⟨o,w,?_⟩
  intro r c give same rows perm
  obtain ⟨_,rights,_⟩ := IndividualThingConsistency.reordered_claims r rows perm give Prod.mk a.cut a.knownThrough
  dsimp only
  rw [rights c]
  obtain ⟨base,_,_⟩ := (Composition.witness_iff ..).mp w
  obtain ⟨delivery,_,amounts⟩ := (Composition.witness_iff ..).mp base
  let d := a.history.delivery
  have obligation := valid.1.1.2.1
  change d.hearing.obligation = datedMain d.debtor d.creditor d.terms d.agreementOn d.due d.late d.main d.tender at obligation
  have parties : d.hearing.obligation.duty = ⟨d.debtor,d.creditor,d.terms.main⟩ := by rw [obligation]; rfl
  have demand : d.hearing.MayDemandInKind d.creditor d.debtor d.terms.main ↔ o.1.1.demand d.terms.main :=
    delivery.2 () () (.demand _ _) Iff.rfl
  constructor
  · intro day
    unfold Roster.MayObtain
    simp only [same,← day]
    change (_ ∧ _ ∧ d.hearing.MayDemandInKind d.hearing.obligation.duty.creditor
      d.hearing.obligation.duty.debtor d.hearing.obligation.duty.content) ↔ _
    rw [parties,and_assoc]
    exact and_congr_right fun _ => and_congr_right fun _ => demand
  constructor
  · intro order
    have remaining : o.1.1.remaining = d.stock a.cut := delivery.1.2.1
    have due : d.hearing.obligation.dueDay = d.due := by rw [obligation]; rfl
    have stock : d.hearing.obligation.DueAndOutstanding a.cut.day ↔
        d.due ≤ a.cut.day ∧ o.1.1.remaining = 1 := by
      rw [remaining]
      cases he : d.hearing.obligation.history with
      | pending => simp [DatedDuty.DueAndOutstanding,he,DeliveryHistory.stock,due]
      | fulfilled e =>
        simp [DatedDuty.DueAndOutstanding,he,DeliveryHistory.stock,due,Surety.Moment.before,Nat.not_lt.mpr order]
    unfold Roster.MayObtain
    simp only [same]
    simp [Case.MayDemandInKind,Case.BasisForCoercion,Obligation.MatchesClaim,d,stock,and_assoc]
  · intro file
    obtain ⟨award,read,_,balance,duty,_⟩ := amounts
    rw [file]
    refine ⟨award,?_,balance,duty⟩
    rw [a.history.sameEpisode]
    exact read

/-- В деле о станке конкурирующее требование ошибочно внесено дважды.
На том же срезе остаются определёнными остаток исполнения и убытки. -/
theorem duplicate_competitor_with_damages :
    let a := competingExample
    let p := a.history.pair
    let r := {p.roster with claims := [p.first,p.second,p.second]}
    r.assess p.first.matter.file.ref p.give a.cut a.knownThrough = .error .scope ∧
    ∃ o, ∃ award : Damages.Award String (String × Nat), Composition.Witness (settledDeliveryModel String String String "акт 1") (caseProjection a) o ∧
      (∀ rows, IndividualThingConsistency.Reordering rows r.claims →
        ¬({r with claims := rows}).MayObtain p.first p.give a.cut a.knownThrough) ∧
      o.1.1.remaining = 1 ∧ award.damages = 39 ∧
      p.first.matter.file.award (some ⟨p.first.matter.file.ref,.liable⟩) a.cut a.knownThrough Prod.mk = .ok award := by
  let a := competingExample
  let p := a.history.pair
  let r := {p.roster with claims := [p.first,p.second,p.second]}
  have rejected : r.assess p.first.matter.file.ref p.give a.cut a.knownThrough = .error .scope := rfl
  obtain ⟨o,w,allClaims⟩ := roster_delivery_outcome "акт 1" (caseProjection a) competingExample_valid.1
  have link := allClaims r p.first p.give a.history.sameHearing
  obtain ⟨award,read,balance,_⟩ := (link r.claims (.refl _)).2.2 a.history.sameFile
  obtain ⟨base,_,_⟩ := (Composition.witness_iff ..).mp w
  refine ⟨rejected,o,award,w,?_,base.1.1.2.1,balance.trans ?_,read⟩
  · intro rows perm allowed
    obtain ⟨⟨_,⟨holder,priority⟩⟩,_⟩ := ((link rows perm).2.1 (by decide)).mp allowed
    change r.assess p.first.matter.file.ref p.give a.cut a.knownThrough = .ok (.preferred holder) at priority
    rw [rejected] at priority
    contradiction
  · exact (base.2 (.inr ()) (.inr Prod.mk) (.inr (.balance 39)) rfl).symm

/-- Денежный ответ самого реестра при отдельном требовании об убытках
от просрочки. Обе оценки используют один файл и зафиксированные в нём
условия санкции, включая платежи и возможное погашение всей суммы. -/
theorem roster_delay_damages [DecidableEq K] [DecidableEq P] [DecidableEq A] (judgment : K)
    (a : Assessment (DeliveryLossHistory K P A) Unit)
    (valid : (settledDeliveryModel K P A judgment).admissible a)
    (r : Roster K P A) (c : Claim K P A)
    (file : c.matter.file = a.history.loss.file)
    (entry : r.claimRecords c.matter.file.ref = [c]) (debtor : c.matter.file.ref.debtor = r.debtor)
    (complete : r.completeThrough.before a.cut = false)
    (liable : c.matter.breach = ⟨c.matter.file.ref,.liable⟩)
    (contract : c.matter.contract = c.matter.file.ref.contract)
    (duty : c.matter.principalDuty = c.matter.file.ref.duty)
    (choice : c.damagesInstead = none) (heads : c.substituteHeads = [])
    (payments : c.substitutePayments = [])
    (terms : c.matter.sanction.usesFiledTerms c.matter.lossRule
      (c.matter.lossChoices.getD ⟨c.matter.file.completeThrough,[]⟩) = true) :
    ∃ o, ∃ award : Damages.Award P (K × Nat),
      Composition.Witness (settledDeliveryModel K P A judgment) a o ∧
      (∀ rows, IndividualThingConsistency.Reordering rows r.claims →
        ({r with claims := rows}).money c.matter.file.ref a.cut a.knownThrough Prod.mk = .ok award) ∧
      award.damages = o.1.2.2 ∧ award.damagesDuty =
        Money.paymentDuty a.history.delivery.debtor a.history.delivery.creditor
          (Prod.mk c.matter.file.market.currency) o.1.2.2 := by
  obtain ⟨o,w⟩ := settled_delivery_realizable judgment a valid
  obtain ⟨base,_,_⟩ := (Composition.witness_iff ..).mp w
  obtain ⟨_,_,⟨award,read,_,balance,payment,_⟩⟩ := (Composition.witness_iff ..).mp base
  have clock : a.knownThrough.before a.cut = false := valid.1.1.1.1
  obtain ⟨fileComplete,_⟩ := FullDamagesConsistency.file_evidence (lossProjection a) valid.1.2
  have evidence : c.matter.file.completeThrough.before a.cut = false := by rw [file]; exact fileComplete
  have evaluation : c.matter.file.award (some c.matter.breach) a.cut a.knownThrough Prod.mk = .ok award := by
    rw [liable,file,a.history.sameEpisode]
    exact read
  have direct := r.money_independent c a.cut a.knownThrough Prod.mk entry debtor clock complete evidence
    (congrArg Damages.Breach.ref liable) contract duty choice heads payments
  refine ⟨o,award,w,?_,balance,by simpa only [file] using payment⟩
  intro rows perm
  obtain ⟨_,_,same⟩ := IndividualThingConsistency.reordered_claims r rows perm
    (fun _ _ => none) Prod.mk a.cut a.knownThrough
  rw [same,direct]
  simp [Damages.PenaltyRecovery.award,terms,evaluation,pure,Except.pure,bind,Except.bind,Except.mapError]

/-- В том же деле 30 за аренду и 9 упущенной прибыли уменьшаются на
поступившее возмещение. Повторная запись конкурента и любая перестановка
реестра сохраняют денежный ответ по собственному требованию покупателя. -/
theorem delay_damages_after_payment (paid : Nat) :
    let a := deliveryLossExample paid
    let p := competingExample.history.pair
    let c := {p.first with matter := {p.first.matter with file := a.history.loss.file}}
    let r := {p.roster with claims := [c,p.second,p.second]}
    ∃ o, Composition.Witness (settledDeliveryModel String String String "акт 1") a o ∧
      o.1.1.remaining = 0 ∧ o.1.2.2 = 39 - paid ∧
      ∀ rows, IndividualThingConsistency.Reordering rows r.claims →
        (({r with claims := rows}).money c.matter.file.ref a.cut a.knownThrough Prod.mk).map
          Damages.Award.damages = .ok (39 - paid) := by
  let a := deliveryLossExample paid
  let p := competingExample.history.pair
  let c := {p.first with matter := {p.first.matter with file := a.history.loss.file}}
  let r := {p.roster with claims := [c,p.second,p.second]}
  have valid : (settledDeliveryModel String String String "акт 1").admissible a := by
    apply (settled_domain _ _).mpr
    refine ⟨creditedDelivery_valid,⟨(by decide : "аренда станка" ≠ "простой"),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩⟩
    let row : Damages.Receipt String String := ⟨a.history.loss.file.ref,"возмещение","рубль",
      a.knownThrough,a.knownThrough,.paidDamages,paid⟩
    change a.history.loss.file.entries a.cut a.knownThrough = .ok [row]
    have rows : a.history.loss.file.receipts = [row] := rfl
    have self : (row != row) = false := by simp
    unfold Damages.File.entries
    rw [rows]
    have visibleRows : [row].filter (fun x => x.ref == a.history.loss.file.ref && !a.cut.before x.when) = [row] := rfl
    rw [visibleRows]
    have conflict : [row].any (fun other => other.id == row.id && other != row) = false := by
      simp only [List.any_cons,beq_self_eq_true,self]; rfl
    simp only [ForIn.forIn,List.forIn,List.forIn.loop,bind,Except.bind,pure,Except.pure]
    simp only [show (row.when.before a.history.loss.file.ref.occurred || row.known.before row.when) = false from rfl,
      show a.knownThrough.before row.known = false from rfl,
      show (row.currency != a.history.loss.file.market.currency) = false from rfl,conflict]
    rfl
  obtain ⟨o,award,w,money,balance,_⟩ := roster_delay_damages "акт 1" a valid r c
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨base,_,_⟩ := (Composition.witness_iff ..).mp w
  have rest : o.1.2.2 = 39 - paid :=
    (base.2 (.inr ()) (.inr Prod.mk) (.inr (.balance (39-paid))) (by
      change 39 - paid = 39 - (0 + paid)
      rw [Nat.zero_add])).symm
  refine ⟨o,w,base.1.1.2.1,rest,?_⟩
  intro rows perm
  change (({r with claims := rows}).money c.matter.file.ref a.cut a.knownThrough Prod.mk).map _ = _
  rw [money rows perm]
  exact congrArg Except.ok (balance.trans rest)

/-- Для всякого общего исхода у каждого остатка свой набор зачтённых
платежей. Возврат имущества и иные основания оценки уже учтены в чистых потерях. -/
theorem payment_balances_by_purpose [DecidableEq K] [DecidableEq P] [DecidableEq A] (judgment : K)
    (a : Assessment (DeliveryLossHistory K P A) Unit) (o)
    (w : Composition.Witness (settledDeliveryModel K P A judgment) a o) :
    let rows := a.history.loss.entries
    let damages := rows.filter (fun r => r.credit == .paidDamages)
    let court := rows.filter (fun r => r.credit == .paidCourtAward judgment)
    o.1.2.2 = o.1.2.1.net - Damages.sumCredits damages .paidDamages ∧
    o.2.map CourtPayment.Balance.unpaid =
      (if CourtPayment.supportedCredits a.history.delivery.record court judgment a.cut then
        .ok (o.1.1.award - Damages.sumCredits court (.paidCourtAward judgment))
       else .error (.exceedsAccrued a.cut)) := by
  let rows := a.history.loss.entries
  have keep (kind : Damages.Credit K) := CourtPayment.sumCredits_filter rows kind
    (fun r => r.credit == kind) (fun _ _ h => by simp [h])
  have checked := CourtPayment.supportedCredits_filter a.history.delivery.record rows judgment a.cut
    (fun r => r.credit == .paidCourtAward judgment) (fun _ _ h => by simp [h])
  obtain ⟨base,_,court⟩ := (Composition.witness_iff ..).mp w
  obtain ⟨_,loss,_⟩ := (Composition.witness_iff ..).mp base
  dsimp only
  rw [keep,keep,checked]
  constructor
  · have cash := (loss.2 () Prod.mk (.balance _) rfl).symm
    rw [loss.1.1,cash]
    simp [Damages.Loss.net,lossProjection,Projection.apply]
    rfl
  · change settlesTo a judgment o.1.1.award o.2 at court
    cases run : o.2 with
    | error e =>
      rw [run] at court
      obtain ⟨over,rfl⟩ := court
      unfold supportedSettlement at over
      simp [over,Except.map]
    | ok b =>
      rw [run] at court
      obtain ⟨valid,_,credit,remains,_⟩ := court
      unfold supportedSettlement at valid
      rw [← credit]
      simp [valid,Except.map,show b.unpaid = o.1.1.award - b.credited by omega]

private def separatePayments (damagesPaid courtPaid : Nat) :
    Assessment (DeliveryLossHistory String String String) Unit :=
  let a := deliveryLossExample damagesPaid
  let row := awardReceipt "судебный платёж" "акт 1" 20 courtPaid
  let loss := a.history.loss
  {a with history := {a.history with loss := {loss with
    file := {loss.file with receipts := row :: loss.file.receipts}
    entries := loss.entries ++ [row]}}}

private theorem separatePayments_valid (d j : Nat) :
    (settledDeliveryModel String String String "акт 1").admissible (separatePayments d j) := by
  apply (settled_domain _ _).mpr
  refine ⟨creditedDelivery_valid,⟨(by decide : "аренда станка" ≠ "простой"),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩⟩
  let a := separatePayments d j
  let x := awardReceipt "судебный платёж" "акт 1" 20 j
  let y : Damages.Receipt String String := ⟨a.history.loss.file.ref,"возмещение","рубль",
    a.knownThrough,a.knownThrough,.paidDamages,d⟩
  change a.history.loss.file.entries a.cut a.knownThrough = .ok [y,x]
  unfold Damages.File.entries
  have visible : a.history.loss.file.receipts.filter (fun r => r.ref == a.history.loss.file.ref &&
      !a.cut.before r.when) = [x,y] := rfl
  rw [visible]
  have noX : [x,y].any (fun other => other.id == x.id && other != x) = false := by
    simp only [List.any_cons,beq_self_eq_true,show (x != x) = false by simp,
      show (y.id == x.id) = false from rfl]; rfl
  have noY : [x,y].any (fun other => other.id == y.id && other != y) = false := by
    simp only [List.any_cons,beq_self_eq_true,show (y != y) = false by simp,
      show (x.id == y.id) = false from rfl]; rfl
  simp only [ForIn.forIn,List.forIn,List.forIn.loop,bind,Except.bind,pure,Except.pure,noX,noY]
  rfl

/-- Две квитанции на конечную дату: самостоятельные потери и судебная
неустойка по названному акту. Размер любой из сумм произволен. -/
theorem separate_payment_balances (damagesPaid courtPaid : Nat) :
    let a := separatePayments damagesPaid courtPaid
    let p := competingExample.history.pair
    let c := {p.first with matter := {p.first.matter with file := a.history.loss.file}}
    let r := {p.roster with claims := [c,p.second]}
    ∃ o, Composition.Witness (settledDeliveryModel String String String "акт 1") a o ∧
      (r.money c.matter.file.ref a.cut a.knownThrough Prod.mk).map Damages.Award.damages = .ok (39 - damagesPaid) ∧
      o.1.2.2 = 39 - damagesPaid ∧
      o.2.map CourtPayment.Balance.unpaid =
        (if courtPaid ≤ 10 then .ok (10 - courtPaid) else .error (.exceedsAccrued a.cut)) := by
  let a := separatePayments damagesPaid courtPaid
  let p := competingExample.history.pair
  let c := {p.first with matter := {p.first.matter with file := a.history.loss.file}}
  let r := {p.roster with claims := [c,p.second]}
  have valid := separatePayments_valid damagesPaid courtPaid
  obtain ⟨o,award,w,money,balance,_⟩ := roster_delay_damages "акт 1" a valid r c
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨base,_,court⟩ := (Composition.witness_iff ..).mp w
  have loss : o.1.2.2 = 39 - damagesPaid :=
    (base.2 (.inr ()) (.inr Prod.mk) (.inr (.balance (39-damagesPaid))) (by
      change 39 - damagesPaid = 39 - (0 + damagesPaid)
      rw [Nat.zero_add])).symm
  have direct := money r.claims (.refl _)
  change r.money c.matter.file.ref a.cut a.knownThrough Prod.mk = .ok award at direct
  refine ⟨o,w,?_,loss,?_⟩
  · change (r.money _ _ _ _).map _ = _
    rw [direct]
    exact congrArg Except.ok (balance.trans loss)
  have paid : Damages.sumCredits a.history.loss.entries (.paidCourtAward "акт 1") = courtPaid := by
    change 0 + courtPaid = courtPaid
    exact Nat.zero_add _
  have checks : supportedSettlement a "акт 1" = decide (courtPaid ≤ 10) := by
    change (decide (0 + courtPaid ≤ 10) && (true && (decide (0 + courtPaid ≤ 10) && true))) = _
    simp
  have accrued : o.1.1.award = 10 := base.2 (.inl ()) (.inl ()) (.inl (.award .record 10)) rfl
  change settlesTo a "акт 1" o.1.1.award o.2 at court
  change o.2.map _ = if courtPaid ≤ 10 then _ else _
  cases run : o.2 with
  | error e =>
    rw [run] at court
    obtain ⟨over,rfl⟩ := court
    rw [checks] at over
    have excess : ¬ courtPaid ≤ 10 := by simpa using over
    simp [excess,Except.map,a]
  | ok b =>
    rw [run] at court
    obtain ⟨allowed,_,credit,remains,_⟩ := court
    rw [checks] at allowed
    have le := of_decide_eq_true allowed
    rw [paid] at credit
    rw [accrued,credit] at remains
    simp [le,Except.map,show b.unpaid = 10 - courtPaid by omega]

/-- Реконструкция книги на дату оценки. Три разные обязанности по одному
делу: передача вещи, возмещение чистых потерь и уплата по судебному акту.
Начисления берутся на этот срез, а у каждой оплаты сохраняется её дата. -/
def deliveryPaymentBook [DecidableEq K] (a : Assessment (DeliveryLossHistory K P A) Unit)
    (lossDuty courtDuty judgment : K) (loss court : Nat) : Discharge.Book K P :=
  let main := a.history.delivery.schedule
  let schedule := fun id kind gross => ScheduleBalance.receiptSchedule {main.ref with duty := id}
    kind gross a.cut a.history.loss.entries
  {duties := [⟨{schedule := main},false⟩,⟨{schedule := schedule lossDuty .paidDamages loss},true⟩,
    ⟨{schedule := schedule courtDuty (.paidCourtAward judgment) court},true⟩]}

/-- Сверка трёх остатков на одной дате с учётом неоднозначных идентификаторов. -/
def paymentBookAgrees [DecidableEq K] [DecidableEq P]
    (a : Assessment (DeliveryLossHistory K P A) Unit) (judgment lossDuty courtDuty : K)
    (o : (DeliveryOutcome A × (Damages.Loss × Nat)) × Settlement K P) : Prop :=
      let main := Discharge.Target.ofRef a.history.delivery.schedule.ref
      let book := deliveryPaymentBook a lossDuty courtDuty judgment o.1.2.1.net o.1.1.award
      book.remaining main a.cut a.knownThrough =
        (if lossDuty = main.duty ∨ courtDuty = main.duty then .error .scope else .ok o.1.1.remaining) ∧
      book.remaining {main with duty := lossDuty} a.cut a.knownThrough =
        (if lossDuty = main.duty ∨ lossDuty = courtDuty then .error .scope else .ok o.1.2.2) ∧
      ∀ b, o.2 = .ok b → book.remaining {main with duty := courtDuty} a.cut a.knownThrough =
        (if courtDuty = main.duty ∨ lossDuty = courtDuty then .error .scope else .ok b.unpaid)

theorem delivery_payment_book_by_key [DecidableEq K] [DecidableEq P] [DecidableEq A] (judgment lossDuty courtDuty : K)
    (a : Assessment (DeliveryLossHistory K P A) Unit) (valid : (settledDeliveryModel K P A judgment).admissible a) :
    ∃ o, Composition.Witness (settledDeliveryModel K P A judgment) a o ∧
      paymentBookAgrees a judgment lossDuty courtDuty o := by
  obtain ⟨o,w⟩ := settled_delivery_realizable judgment a valid
  refine ⟨o,w,?_⟩
  let s := a.history.delivery.schedule
  let rows := a.history.loss.entries
  let l := ScheduleBalance.receiptSchedule {s.ref with duty := lossDuty} .paidDamages o.1.2.1.net a.cut rows
  let j := ScheduleBalance.receiptSchedule {s.ref with duty := courtDuty} (.paidCourtAward judgment) o.1.1.award a.cut rows
  let duties : List (Discharge.Duty K P) := [⟨{schedule := s},false⟩,⟨{schedule := l},true⟩,⟨{schedule := j},true⟩]
  let book : Discharge.Book K P := {duties}
  let main := Discharge.Target.ofRef s.ref
  let loss := Discharge.Target.ofRef l.ref
  let court := Discharge.Target.ofRef j.ref
  have find (k : Discharge.Target K P) : book.findDuty k =
      (match duties.filter (fun d => d.target == k) with
      | [d] => .ok d | _ => .error .scope) := rfl
  have noBalance (k : Discharge.Target K P) (bad : book.findDuty k = .error .scope) :
      book.remaining k a.cut a.knownThrough = .error .scope := by
    simp [Discharge.Book.remaining,bad,bind,Except.bind]
  obtain ⟨base,_,courtLaw⟩ := (Composition.witness_iff ..).mp w
  obtain ⟨delivery,_,_⟩ := (Composition.witness_iff ..).mp base
  have clock : a.knownThrough.before a.cut = false := valid.1.1.1.1
  have horizon : s.completeThrough.before a.cut = false := valid.1.1.2.2.1.2.2
  obtain ⟨_,receipts⟩ := FullDamagesConsistency.file_evidence (lossProjection a) valid.1.2
  have timely (r) (mem : r ∈ rows) : a.cut.before r.when = false :=
    (ScheduleBalance.accepted_receipt _ _ _ _ _ receipts r mem).2.2
  have lossFormula := (payment_balances_by_purpose judgment a o w).1
  rw [CourtPayment.sumCredits_filter _ _ _ (fun r _ eq => by simp [eq])] at lossFormula
  change book.remaining main _ _ = _ ∧ book.remaining loss _ _ = _ ∧ ∀ b, _ → book.remaining court _ _ = _
  have equal (x y : Discharge.Target K P) (sameContract : x.contract = y.contract)
      (sameDebtor : x.debtor = y.debtor) (sameCreditor : x.creditor = y.creditor) :
      (x == y) = (x.duty == y.duty) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · exact congrArg Discharge.Target.duty
    · intro h
      cases x; cases y; simp_all
  have sym (x y : K) : (x == y) = (y == x) := Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)
  have keys (k : Discharge.Target K P) (hc : k.contract = main.contract)
      (hd : k.debtor = main.debtor) (hr : k.creditor = main.creditor) :
      book.findDuty k =
      (match ((if main.duty == k.duty then [⟨{schedule := s},false⟩] else []) ++
        (if lossDuty == k.duty then [⟨{schedule := l},true⟩] else []) ++
        (if courtDuty == k.duty then [⟨{schedule := j},true⟩] else []) : List (Discharge.Duty K P)) with
        | [d] => .ok d | _ => .error .scope) := by
    rw [find]
    simp only [duties,List.filter,Discharge.Duty.target]
    rw [equal (Discharge.Target.ofRef s.ref) k hc.symm hd.symm hr.symm,
      equal (Discharge.Target.ofRef l.ref) k hc.symm hd.symm hr.symm,
      equal (Discharge.Target.ofRef j.ref) k hc.symm hd.symm hr.symm]
    simp only [show (Discharge.Target.ofRef s.ref).duty = main.duty from rfl,
      show (Discharge.Target.ofRef l.ref).duty = lossDuty from rfl,
      show (Discharge.Target.ofRef j.ref).duty = courtDuty from rfl]
    cases main.duty == k.duty <;> cases lossDuty == k.duty <;> cases courtDuty == k.duty <;> rfl
  constructor
  · have run := keys main rfl rfl rfl
    by_cases lm : lossDuty = main.duty <;> by_cases cm : courtDuty = main.duty
    all_goals simp [lm,cm] at run ⊢
    all_goals try exact noBalance _ run
    have one := delivery.2 () () (.balance _) rfl
    change (ScheduleBalance.book s false).remaining main a.cut a.knownThrough = .ok o.1.1.remaining at one
    exact (ScheduleBalance.remaining_in_book s false duties _ _ run clock horizon).trans
      ((ScheduleBalance.remaining s false _ _ clock horizon).symm.trans one)
  constructor
  · have run := keys loss rfl rfl rfl
    have own : loss.duty = lossDuty := rfl
    by_cases lm : lossDuty = main.duty <;> by_cases lj : lossDuty = courtDuty
    all_goals simp [own,show (main.duty == lossDuty) = (lossDuty == main.duty) from sym _ _,
      show (courtDuty == lossDuty) = (lossDuty == courtDuty) from sym _ _,lm,lj] at run ⊢
    all_goals try exact noBalance _ run
    all_goals try (by_cases main.duty = courtDuty <;> simp_all only [if_pos,if_neg] <;> exact noBalance _ run)
    rw [lossFormula]
    exact ScheduleBalance.receipt_balance _ _ _ _ _ _ duties run timely clock
  · intro b ok
    have run := keys court rfl rfl rfl
    have own : court.duty = courtDuty := rfl
    by_cases cm : courtDuty = main.duty <;> by_cases lj : lossDuty = courtDuty
    all_goals simp [own,show (main.duty == courtDuty) = (courtDuty == main.duty) from sym _ _,cm,lj] at run ⊢
    all_goals try exact noBalance _ run
    change settlesTo a judgment o.1.1.award o.2 at courtLaw
    rw [ok] at courtLaw
    obtain ⟨_,_,credited,total,_⟩ := courtLaw
    rw [credited] at total
    have rest : b.unpaid = o.1.1.award - Damages.sumCredits rows (.paidCourtAward judgment) := by
      change b.unpaid + Damages.sumCredits rows (.paidCourtAward judgment) = o.1.1.award at total
      omega
    rw [rest]
    exact ScheduleBalance.receipt_balance _ _ _ _ _ _ duties run timely clock

theorem delivery_payment_book_agrees [DecidableEq K] [DecidableEq P] [DecidableEq A] (judgment lossDuty courtDuty : K)
    (a : Assessment (DeliveryLossHistory K P A) Unit) (valid : (settledDeliveryModel K P A judgment).admissible a)
    (distinct : lossDuty ≠ courtDuty) (lossMain : lossDuty ≠ a.history.delivery.duty)
    (courtMain : courtDuty ≠ a.history.delivery.duty) :
    ∃ o, Composition.Witness (settledDeliveryModel K P A judgment) a o ∧
      let main := Discharge.Target.ofRef a.history.delivery.schedule.ref
      let book := deliveryPaymentBook a lossDuty courtDuty judgment o.1.2.1.net o.1.1.award
      book.remaining main a.cut a.knownThrough = .ok o.1.1.remaining ∧
      book.remaining {main with duty := lossDuty} a.cut a.knownThrough = .ok o.1.2.2 ∧
      ∀ b, o.2 = .ok b → book.remaining {main with duty := courtDuty} a.cut a.knownThrough = .ok b.unpaid := by
  simpa [paymentBookAgrees,DeliveryHistory.schedule,Discharge.Target.ofRef,Delay.Schedule.ofDatedDuty,
    distinct,lossMain,courtMain] using delivery_payment_book_by_key judgment lossDuty courtDuty a valid

/-- В примере обе денежные обязанности и исполненная передача читаются из
одной книги при любых двух суммах оплат. При превышении начисления судебный
расчёт сохраняет пробел независимо от ответа по убыткам. -/
theorem separate_payments_in_book (damagesPaid courtPaid : Nat) :
    let a := separatePayments damagesPaid courtPaid
    let main := Discharge.Target.ofRef a.history.delivery.schedule.ref
    let book := deliveryPaymentBook a "убытки" "судебная неустойка" "акт 1" 39 10
    book.remaining main a.cut a.knownThrough = .ok 0 ∧
      book.remaining {main with duty := "убытки"} a.cut a.knownThrough = .ok (39 - damagesPaid) ∧
      (courtPaid ≤ 10 → book.remaining {main with duty := "судебная неустойка"} a.cut a.knownThrough =
        .ok (10 - courtPaid)) ∧
      (10 < courtPaid → readSettlement a "акт 1" = .error (.exceedsAccrued a.cut)) := by
  let a := separatePayments damagesPaid courtPaid
  have valid := separatePayments_valid damagesPaid courtPaid
  obtain ⟨o,w,main,loss,court⟩ := delivery_payment_book_agrees "акт 1" "убытки" "судебная неустойка" a valid
    (by decide) (by decide : "убытки" ≠ "передача") (by decide : "судебная неустойка" ≠ "передача")
  obtain ⟨other,wo,_,amount,judgment⟩ := separate_payment_balances damagesPaid courtPaid
  obtain rfl := settled_delivery_unique "акт 1" a other o wo w
  obtain ⟨base,paid,_⟩ := (Composition.witness_iff ..).mp w
  have gross : other.1.2.1.net = 39 := by rw [base.1.2.1.1]; rfl
  have accrued : other.1.1.award = 10 := base.2 (.inl ()) (.inl ()) (.inl (.award .record 10)) rfl
  have remaining : other.1.1.remaining = 0 := base.1.1.2.1
  rw [gross,accrued,remaining] at main
  rw [gross,accrued,amount] at loss
  rw [gross,accrued] at court
  refine ⟨main,loss,?_,?_⟩
  · intro fits
    rw [if_pos fits] at judgment
    cases run : other.2 with
    | error e => rw [run] at judgment; contradiction
    | ok b =>
      rw [run] at judgment
      exact (court b run).trans (congrArg Except.ok (Except.ok.inj judgment))
  · intro over
    rw [if_neg (Nat.not_le_of_lt over)] at judgment
    have read : other.2 = readSettlement a "акт 1" := paid.2 () () _ rfl
    rw [← read]
    cases run : other.2 with
    | ok b => rw [run] at judgment; contradiction
    | error e => rw [run] at judgment; exact congrArg Except.error (Except.error.inj judgment)

/-- Две разные ошибки обозначения в деле с выплатами 9 и 4. -/
theorem ambiguous_book_identifiers :
    let a := separatePayments 9 4
    let main := Discharge.Target.ofRef a.history.delivery.schedule.ref
    let cash := deliveryPaymentBook a "оплата" "оплата" "акт 1" 39 10
    let mixed := deliveryPaymentBook a main.duty "акт" "акт 1" 39 10
    cash.remaining main a.cut a.knownThrough = .ok 0 ∧
      cash.remaining {main with duty := "оплата"} a.cut a.knownThrough = .error .scope ∧
      mixed.remaining main a.cut a.knownThrough = .error .scope ∧
      mixed.remaining {main with duty := "акт"} a.cut a.knownThrough = .ok 6 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Совместный исход дела с двумя конкурирующими покупателями дополнительно
проверяется по трём записям одной книги на том же срезе. -/
def competingBookModel (K P A : Type) [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (judgment lossDuty courtDuty : K) :=
  let m := competingDeliveryModel K P A judgment
  {m with possible := fun a o =>
    m.possible a o ∧
    paymentBookAgrees (caseProjection a) judgment lossDuty courtDuty o.1}

/-- Каждый допустимый исход прежней модели проходит и проверку по книге.
Доказательство использует единственность денежного исхода исходного дела. -/
theorem competing_book_witness_iff [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (judgment lossDuty courtDuty : K) (a : Assessment (CompetingHistory K P A) Unit)
    (valid : (competingDeliveryModel K P A judgment).admissible a) (o) :
    Composition.Witness (competingBookModel K P A judgment lossDuty courtDuty) a o ↔
      Composition.Witness (competingDeliveryModel K P A judgment) a o := by
  constructor
  · intro w
    exact ⟨w.1.1,w.2⟩
  · intro w
    obtain ⟨base,_,_⟩ := (Composition.witness_iff ..).mp w
    obtain ⟨x,wx,book⟩ := delivery_payment_book_by_key judgment lossDuty courtDuty (caseProjection a) valid.1
    have same := settled_delivery_unique judgment _ x o.1 wx base
    subst x
    exact ⟨⟨w.1,book⟩,w.2⟩

theorem competing_book_realizable [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (judgment lossDuty courtDuty : K) :
    JointlyRealizable (competingBookModel K P A judgment lossDuty courtDuty) := by
  intro a valid
  obtain ⟨o,w⟩ := competing_delivery_realizable judgment a valid
  exact ⟨o,(competing_book_witness_iff judgment lossDuty courtDuty a valid o).mpr w⟩

/-- Начиная с момента дневной проводки право старшего покупателя проверяется
по остатку в книге, в том числе когда даты рассмотрения и среза различны. -/
theorem competing_priority_from_book [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (judgment lossDuty courtDuty : K) (a : Assessment (CompetingHistory K P A) Unit) (o)
    (w : Composition.Witness (competingBookModel K P A judgment lossDuty courtDuty) a o)
    (lossMain : lossDuty ≠ a.history.caseFile.delivery.duty)
    (courtMain : courtDuty ≠ a.history.caseFile.delivery.duty)
    (posted : a.history.caseFile.delivery.order ≤ a.cut.withinDay) :
    let d := a.history.caseFile.delivery
    let book := deliveryPaymentBook (caseProjection a) lossDuty courtDuty judgment o.1.1.2.1.net o.1.1.1.award
    let pair := a.history.pair
    ¬pair.roster.MayObtain pair.second pair.give a.cut a.knownThrough ∧
      (pair.roster.MayObtain pair.first pair.give a.cut a.knownThrough ↔ d.due ≤ a.cut.day ∧
      book.remaining (Discharge.Target.ofRef d.schedule.ref) a.cut a.knownThrough = .ok 1 ∧
      ¬∃ src, d.hearing.excludesCoercion src) := by
  have original : Composition.Witness (competingDeliveryModel K P A judgment) a o := ⟨w.1.1,w.2⟩
  obtain ⟨_,rank,agree⟩ := (Composition.witness_iff ..).mp original
  obtain ⟨main,_,_⟩ := w.1.2
  have idEq : (Discharge.Target.ofRef (caseProjection a).history.delivery.schedule.ref).duty =
      a.history.caseFile.delivery.duty := rfl
  simp only [idEq,lossMain,courtMain,or_self,if_false] at main
  dsimp only
  have primary : a.history.pair.roster.MayObtain a.history.pair.first a.history.pair.give a.cut a.knownThrough ↔
      o.2.2 true := by
    constructor
    · exact rank.2 () true .mayObtain
    · intro winner
      exact Classical.byContradiction (fun barred => (rank.2 () true .barred barred) winner)
  refine ⟨fun claim => agree.2.1 (rank.2 () false .mayObtain claim),primary.trans ?_⟩
  rw [show (deliveryPaymentBook (caseProjection a) lossDuty courtDuty judgment o.1.1.2.1.net o.1.1.1.award).remaining
      (Discharge.Target.ofRef a.history.caseFile.delivery.schedule.ref) a.cut a.knownThrough = .ok o.1.1.1.remaining from main]
  simpa only [Except.ok.injEq] using agree.2.2.1 posted

/-- Две денежные строки ошибочно названы одинаково. В этом деле старший
покупатель сохраняет право получить станок; денежный остаток по общему
идентификатору прочитать нельзя. -/
theorem competing_buyers_ambiguous_payments :
    let a := competingExample
    ∃ o, Composition.Witness (competingBookModel String String String "акт 1" "оплата" "оплата") a o ∧
      o.2.2 true ∧ ¬o.2.2 false ∧ o.1.1.2.2 = 39 ∧
      let book := deliveryPaymentBook (caseProjection a) "оплата" "оплата" "акт 1" o.1.1.2.1.net o.1.1.1.award
      let main := Discharge.Target.ofRef a.history.caseFile.delivery.schedule.ref
      book.remaining main a.cut a.knownThrough = .ok 1 ∧
        book.remaining {main with duty := "оплата"} a.cut a.knownThrough = .error .scope := by
  obtain ⟨o,w,_,priority,barred,stock,_,amount,_⟩ := competing_buyers_with_court_payment
  have joint := (competing_book_witness_iff "акт 1" "оплата" "оплата" competingExample competingExample_valid o).mpr w
  obtain ⟨main,loss,_⟩ := joint.1.2
  exact ⟨o,joint,priority,barred,amount,main.trans (congrArg Except.ok stock),loss⟩

private def filingProjection (first second : Option Surety.Moment) :
    Projection (CompetingHistory K P A) Unit (IndividualThingConsistency.FilingHistory K P A) Unit :=
  ⟨fun h => ⟨h.pair,first,second⟩,id⟩

/-- Общая история при пересечении интервалов возникновения. Даты первых
учтённых исков проверяются по реестру в условии допустимости. -/
def filingBookModel (K P A : Type) [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (judgment lossDuty courtDuty : K) (first second : Option Surety.Moment) :=
  Composition.model (settledDeliveryModel K P A judgment) (IndividualThingConsistency.filingsModel K P A)
    caseProjection (filingProjection first second) (fun a out rank =>
      let d := a.history.caseFile.delivery
      let preferred := ∃ holder, (rank true).1 = Outcome.preferred holder
      paymentBookAgrees (caseProjection a) judgment lossDuty courtDuty out ∧
      (d.hearing.asOf = a.cut.day → ((rank true).2 ↔ preferred ∧ out.1.1.demand d.terms.main)) ∧
      (d.order ≤ a.cut.withinDay → ((rank true).2 ↔ preferred ∧ d.due ≤ a.cut.day ∧
        out.1.1.remaining = 1 ∧ ¬∃ src, d.hearing.excludesCoercion src)))

theorem filing_book_realizable [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (judgment lossDuty courtDuty : K) (first second : Option Surety.Moment) :
    JointlyRealizable (filingBookModel K P A judgment lossDuty courtDuty first second) := by
  apply (Composition.joint_iff ..).mpr
  intro a valid suits
  let p := a.history.pair
  obtain ⟨out,w,allClaims⟩ := roster_delivery_outcome judgment (caseProjection a) valid
  obtain ⟨other,wo,book⟩ := delivery_payment_book_by_key judgment lossDuty courtDuty (caseProjection a) valid
  obtain rfl := settled_delivery_unique judgment _ other out wo w
  obtain ⟨rank,wr⟩ := IndividualThingConsistency.filings_jointly_realizable _ suits
  have admissible : p.overlapping a.cut a.knownThrough := suits.1
  have member : p.first ∈ p.roster.claims := by rcases admissible.1 with h | h <;> simp [h]
  have result : p.roster.assess p.first.matter.file.ref p.give a.cut a.knownThrough = .ok (rank true).1 :=
    wr.2 () true (.assessment _) rfl
  have actual : (rank true).2 ↔ p.roster.MayObtain p.first p.give a.cut a.knownThrough := by
    refine ⟨fun h => Classical.byContradiction (fun bad => (wr.2 () true .barred bad) h),wr.2 () true .mayObtain⟩
  have ready := allClaims p.roster p.first p.give a.history.sameHearing p.roster.claims (.refl _)
  have byRank : (p.first ∈ p.roster.claims ∧ ∃ h,
      p.roster.assess p.first.matter.file.ref p.give a.cut a.knownThrough = .ok (.preferred h)) ↔
      ∃ h, (rank true).1 = .preferred h := by simp [result,member]
  refine ⟨other,rank,w,wr,book,?_,?_⟩
  · intro day
    exact actual.trans ((ready.1 day).trans (and_congr_left (fun _ => byRank)))
  · intro posted
    exact actual.trans ((ready.2.1 posted).trans (and_congr_left (fun _ => byRank)))

theorem filing_book_unique [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (judgment lossDuty courtDuty : K) (first second : Option Surety.Moment)
    (a : Assessment (CompetingHistory K P A) Unit) (x y)
    (hx : Composition.Witness (filingBookModel K P A judgment lossDuty courtDuty first second) a x)
    (hy : Composition.Witness (filingBookModel K P A judgment lossDuty courtDuty first second) a y) : x = y := by
  obtain ⟨px,rx,_⟩ := (Composition.witness_iff ..).mp hx
  obtain ⟨py,ry,_⟩ := (Composition.witness_iff ..).mp hy
  apply Prod.ext (settled_delivery_unique judgment _ _ _ px py)
  funext side
  have status := (rx.1 side).1.trans (ry.1 side).1.symm
  apply Prod.ext status
  apply propext
  exact (rx.1 side).2.trans (by simpa only [status] using (ry.1 side).2.symm)

/-- При установленных результатах учёта исков очередь открыта для обоих
ровно при равенстве первых дат, включая отсутствие исков у обоих. -/
theorem filing_book_priority_gap [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (judgment lossDuty courtDuty : K) (first second : Option Surety.Moment)
    (a : Assessment (CompetingHistory K P A) Unit) (side : Bool) :
    (filingBookModel K P A judgment lossDuty courtDuty first second).gap a (.inr side) ↔ first = second := by
  change (if side then filingPriority first second else filingPriority second first : Outcome P) = .priorityOpen ↔ _
  cases side <;> cases first <;> cases second <;> simp [filingPriority]
  all_goals
    rename_i x y
    cases x; cases y
    simp [Surety.Moment.before,Surety.Moment.mk.injEq]
    split <;> simp_all <;> omega

theorem simultaneous_suits_with_book :
    let a := filedExample .delivery 11
    let stamp := some (⟨11,12⟩ : Surety.Moment)
    let m := filingBookModel String String String "акт 1" "убытки" "акт" stamp stamp
    ∃ o, Composition.Witness m a o ∧
      (∀ side, (o.2 side).1 = .priorityOpen ∧ ¬(o.2 side).2) ∧
      o.1.1.1.remaining = 1 ∧ o.1.1.2.2 = 39 ∧ (o.1.2.map CourtPayment.Balance.unpaid) = .ok 0 := by
  let a := filedExample .delivery 11
  let stamp := some (⟨11,12⟩ : Surety.Moment)
  have valid : (IndividualThingConsistency.filingsModel String String String).admissible
      (filingProjection stamp stamp a) := by
    exact ⟨overlapExample_supported,rfl,rfl⟩
  obtain ⟨o,w⟩ := filing_book_realizable "акт 1" "убытки" "акт" stamp stamp a ⟨competingExample_valid.1,valid⟩
  obtain ⟨paid,rank,_⟩ := (Composition.witness_iff ..).mp w
  obtain ⟨base,settled,_⟩ := (Composition.witness_iff ..).mp paid
  refine ⟨o,w,?_,base.1.1.2.1,(base.2 (.inr ()) (.inr Prod.mk) (.inr (.balance 39)) rfl).symm,?_⟩
  · intro side
    have tie : (o.2 side).1 = .priorityOpen := by cases side <;> exact (rank.1 _).1
    refine ⟨tie,fun h => ?_⟩
    obtain ⟨⟨holder,preferred⟩,_⟩ := (rank.1 side).2.mp h
    rw [tie] at preferred
    contradiction
  · rw [settled.2 () () _ rfl]
    rfl

/-- Замена выписки об обращениях сохраняет дело, оба обязательства и даты оценки. -/
def CompetingHistory.withFilings (h : CompetingHistory K P A) (rows : List (Filing K P)) :
    CompetingHistory K P A :=
  {h with pair := {h.pair with roster := {h.pair.roster with filings := rows}}}

/-- При двух допустимых выписках меняется лишь очередность. Полный исход
совпадает ровно тогда, когда сохранилось решение о старшинстве по обеим сторонам. -/
theorem filing_book_change [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (judgment lossDuty courtDuty : K) (f g f' g' : Option Surety.Moment)
    (a : Assessment (CompetingHistory K P A) Unit) (rows : List (Filing K P)) (x y)
    (hx : Composition.Witness (filingBookModel K P A judgment lossDuty courtDuty f g) a x)
    (hy : Composition.Witness (filingBookModel K P A judgment lossDuty courtDuty f' g')
      {a with history := a.history.withFilings rows} y) :
    x.1 = y.1 ∧ (x = y ↔
      filingPriority (P := P) f g = filingPriority f' g' ∧
      filingPriority (P := P) g f = filingPriority g' f') := by
  obtain ⟨px,rx,_⟩ := (Composition.witness_iff ..).mp hx
  obtain ⟨py,ry,_⟩ := (Composition.witness_iff ..).mp hy
  have base := settled_delivery_unique judgment (caseProjection a) x.1 y.1 px py
  have left (side : Bool) : (x.2 side).1 = (if side then filingPriority f g else filingPriority g f) := (rx.1 side).1
  have right (side : Bool) : (y.2 side).1 = (if side then filingPriority f' g' else filingPriority g' f') := (ry.1 side).1
  refine ⟨base,?_,?_⟩
  · rintro rfl
    exact ⟨(left true).symm.trans (right true),(left false).symm.trans (right false)⟩
  · intro order
    apply Prod.ext base
    funext side
    have same : (x.2 side).1 = (y.2 side).1 := by
      rw [left,right]
      cases side <;> first | exact order.1 | exact order.2
    apply Prod.ext same
    apply propext
    exact (rx.1 side).2.trans (by simpa only [same] using (ry.1 side).2.symm)

/-- Обращение первого покупателя в день 10 предшествует иску второго в
день 11. Вид первого обращения определяет получателя станка. -/
theorem filing_kind_changes_recipient :
    let early := some (⟨10,12⟩ : Surety.Moment)
    let late := some (⟨11,12⟩ : Surety.Moment)
    let model := filingBookModel String String String "акт 1" "убытки" "акт"
    ∃ x y, Composition.Witness (model early late) (filedExample .delivery 10) x ∧
      Composition.Witness (model none late) (filedExample .damages 10) y ∧
      (x.2 true).2 ∧ ¬(x.2 false).2 ∧ ¬(y.2 true).2 ∧ (y.2 false).2 ∧
      x.1 = y.1 ∧ x ≠ y ∧ x.1.1.2.2 = 39 := by
  let early := some (⟨10,12⟩ : Surety.Moment)
  let late := some (⟨11,12⟩ : Surety.Moment)
  let a := filedExample .delivery 10
  let b := filedExample .damages 10
  obtain ⟨x,wx⟩ := filing_book_realizable "акт 1" "убытки" "акт" early late a
    ⟨competingExample_valid.1,overlapExample_supported,rfl,rfl⟩
  obtain ⟨y,wy⟩ := filing_book_realizable "акт 1" "убытки" "акт" none late b
    ⟨competingExample_valid.1,overlapExample_supported,rfl,rfl⟩
  have cmp := filing_book_change "акт 1" "убытки" "акт" early late none late a
    b.history.pair.roster.filings x y wx wy
  obtain ⟨file,first,_⟩ := (Composition.witness_iff ..).mp wx
  obtain ⟨_,second,_⟩ := (Composition.witness_iff ..).mp wy
  obtain ⟨base,_,_⟩ := (Composition.witness_iff ..).mp file
  refine ⟨x,y,wx,wy,?_,?_,?_,?_,cmp.1,?_,(base.2 (.inr ()) (.inr Prod.mk) (.inr (.balance 39)) rfl).symm⟩
  · apply (first.1 true).2.mpr
    exact ⟨⟨none,(first.1 true).1⟩,⟨rfl,rfl,rfl⟩,⟨by decide,(by decide : 12 < 15)⟩,fun ⟨_,bad⟩ => bad⟩
  · intro h
    obtain ⟨⟨holder,yes⟩,_⟩ := (first.1 false).2.mp h
    have denied : (x.2 false).1 = .anotherCreditor := (first.1 false).1
    rw [denied] at yes
    contradiction
  · intro h
    obtain ⟨⟨holder,yes⟩,_⟩ := (second.1 true).2.mp h
    have denied : (y.2 true).1 = .anotherCreditor := (second.1 true).1
    rw [denied] at yes
    contradiction
  · apply (second.1 false).2.mpr
    exact ⟨⟨none,(second.1 false).1⟩,⟨rfl,rfl,rfl⟩,⟨by decide,(by decide : 12 < 15)⟩,fun ⟨_,bad⟩ => bad⟩
  · intro eq
    have impossible := (cmp.2.mp eq).1
    cases impossible

/-- Если у первого покупателя только спорное обращение, исход реестра можно
проверить по двум допустимым выпискам о том же деле. Подтверждение и отказ
сопоставляются при одинаковой дате второго иска. -/
theorem disputed_joint_outcomes [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (judgment lossDuty courtDuty : K) (a : Assessment (CompetingHistory K P A) Unit)
    (valid : (settledDeliveryModel K P A judgment).admissible (caseProjection a))
    (overlap : a.history.pair.overlapping a.cut a.knownThrough) (possible confirmed : Surety.Moment)
    (pending : a.history.pair.roster.firstFiling a.history.pair.first.matter.file.ref a.cut a.knownThrough =
      .ok (none,some possible))
    (fixed : a.history.pair.roster.firstFiling a.history.pair.second.matter.file.ref a.cut a.knownThrough =
      .ok (some confirmed,none))
    (yes no : List (Filing K P))
    (accepted : (IndividualThingConsistency.filingsModel K P A).admissible
      (filingProjection (some possible) (some confirmed) {a with history := a.history.withFilings yes}))
    (rejected : (IndividualThingConsistency.filingsModel K P A).admissible
      (filingProjection none (some confirmed) {a with history := a.history.withFilings no})) :
    let p := a.history.pair
    let first := p.roster.assess p.first.matter.file.ref p.give a.cut a.knownThrough
    let second := p.roster.assess p.second.matter.file.ref p.give a.cut a.knownThrough
    let model := fun f => filingBookModel K P A judgment lossDuty courtDuty f (some confirmed)
    ∃ x y, Composition.Witness (model (some possible)) {a with history := a.history.withFilings yes} x ∧
      Composition.Witness (model none) {a with history := a.history.withFilings no} y ∧
      x.1 = y.1 ∧
      (x = y ↔ first = .ok .anotherCreditor ∧ second = .ok (.preferred none)) ∧
      (x ≠ y ↔ first = .error (.proof p.roster.thing) ∧ second = .error (.proof p.roster.thing)) := by
  let ay := {a with history := a.history.withFilings yes}
  let an := {a with history := a.history.withFilings no}
  obtain ⟨x,wx⟩ := filing_book_realizable judgment lossDuty courtDuty (some possible) (some confirmed) ay ⟨valid,accepted⟩
  obtain ⟨y,wy⟩ := filing_book_realizable judgment lossDuty courtDuty none (some confirmed) an ⟨valid,rejected⟩
  have cmp := filing_book_change judgment lossDuty courtDuty (some possible) (some confirmed)
    none (some confirmed) ay no x y wx wy
  obtain ⟨_,_,resolved,_⟩ := disputed_filing_resolutions judgment a valid overlap possible confirmed pending fixed
  have eq := cmp.2.trans resolved.symm
  obtain ⟨left,right⟩ := a.history.pair.disputed_filing a.cut a.knownThrough overlap possible confirmed pending fixed
  refine ⟨x,y,wx,wy,cmp.1,eq,?_⟩
  rw [ne_eq,eq,left,right]
  cases confirmed.before possible <;> simp

/-- Две крайние квалификации строятся из самого исходного журнала. Во всех
спорных строках первого требования признание датируется моментом оценки. -/
theorem disputed_joint_outcomes_from_register [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (judgment lossDuty courtDuty : K) (a : Assessment (CompetingHistory K P A) Unit)
    (valid : (settledDeliveryModel K P A judgment).admissible (caseProjection a))
    (overlap : a.history.pair.overlapping a.cut a.knownThrough) (possible confirmed : Surety.Moment)
    (pending : a.history.pair.roster.firstFiling a.history.pair.first.matter.file.ref a.cut a.knownThrough =
      .ok (none,some possible))
    (fixed : a.history.pair.roster.firstFiling a.history.pair.second.matter.file.ref a.cut a.knownThrough =
      .ok (some confirmed,none)) :
    let p := a.history.pair
    let resolve := fun accept => p.roster.filings.map
      (fun x => Filing.resolvePending x p.first.matter.file.ref a.cut a.knownThrough accept)
    let first := p.roster.assess p.first.matter.file.ref p.give a.cut a.knownThrough
    let second := p.roster.assess p.second.matter.file.ref p.give a.cut a.knownThrough
    let model := fun f => filingBookModel K P A judgment lossDuty courtDuty f (some confirmed)
    ∃ x y, Composition.Witness (model (some possible)) {a with history := a.history.withFilings (resolve true)} x ∧
      Composition.Witness (model none) {a with history := a.history.withFilings (resolve false)} y ∧
      x.1 = y.1 ∧
      (x = y ↔ first = .ok .anotherCreditor ∧ second = .ok (.preferred none)) ∧
      (x ≠ y ↔ first = .error (.proof p.roster.thing) ∧ second = .error (.proof p.roster.thing)) := by
  let p := a.history.pair
  let resolve (answer : Bool) := p.roster.filings.map
    (fun x => Filing.resolvePending x p.first.matter.file.ref a.cut a.knownThrough answer)
  have clocks : a.knownThrough.before a.cut = false := valid.1.1.1.1
  have refs : p.first.matter.file.ref ≠ p.second.matter.file.ref := by
    obtain ⟨_,_,_,_,_,_,_,distinct,_⟩ := overlap
    exact fun eq => distinct (congrArg Damages.Ref.creditor eq)
  have admissible (answer : Bool) :
      (IndividualThingConsistency.filingsModel K P A).admissible
        (filingProjection (if answer then some possible else none) (some confirmed)
          {a with history := a.history.withFilings (resolve answer)}) := by
    refine ⟨overlap,?_,?_⟩
    · exact p.roster.resolve_pending_filing _ _ _ clocks answer _ pending
    · exact (p.roster.resolve_other_filing _ _ _ _ answer refs).trans fixed
  exact disputed_joint_outcomes judgment lossDuty courtDuty a valid overlap possible confirmed pending fixed
    (resolve true) (resolve false) (admissible true) (admissible false)

/-- Построчная реконструкция сохраняет совместимость с расчётом исполнения.
Для каждого срока указаны исходные записи, которыми подтверждается подача. -/
theorem selected_joint_outcome [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (judgment lossDuty courtDuty : K) (a : Assessment (CompetingHistory K P A) Unit)
    (valid : (settledDeliveryModel K P A judgment).admissible (caseProjection a))
    (overlap : a.history.pair.overlapping a.cut a.knownThrough)
    (known possible : Option Surety.Moment) (confirmed : Surety.Moment) (accept : Filing K P → Bool)
    (run : a.history.pair.roster.firstFiling a.history.pair.first.matter.file.ref a.cut a.knownThrough =
      .ok (known,possible))
    (fixed : a.history.pair.roster.firstFiling a.history.pair.second.matter.file.ref a.cut a.knownThrough =
      .ok (some confirmed,none)) :
    let p := a.history.pair
    let ref := p.first.matter.file.ref
    let rows := p.roster.resolvedFilings ref a.cut a.knownThrough accept
    ∃ first o, Composition.Witness (filingBookModel K P A judgment lossDuty courtDuty first (some confirmed))
      {a with history := a.history.withFilings rows} o ∧
      ∀ t, filedBy first t ↔ ∃ x ∈ p.roster.filings, ∃ d, t.before d = false ∧
        (x.fact ref a.cut a.knownThrough = .confirmed d ∨
          (x.fact ref a.cut a.knownThrough = .pending d ∧ accept x = true)) := by
  let p := a.history.pair
  let ref := p.first.matter.file.ref
  let rows := p.roster.resolvedFilings ref a.cut a.knownThrough accept
  obtain ⟨first,lookup,dates⟩ := p.roster.resolve_selected ref _ _ valid.1.1.1.1 accept known possible run
  have refs : ref ≠ p.second.matter.file.ref := by
    obtain ⟨_,_,_,_,_,_,_,distinct,_⟩ := overlap
    exact fun eq => distinct (congrArg Damages.Ref.creditor eq)
  have other := (p.roster.resolve_selected_other ref _ _ _ accept refs).trans fixed
  obtain ⟨o,w⟩ := filing_book_realizable judgment lossDuty courtDuty first (some confirmed)
    {a with history := a.history.withFilings rows} ⟨valid,overlap,lookup,other⟩
  exact ⟨first,o,w,dates⟩

/-- Две спорных подачи первого покупателя окружают подтверждённую подачу
второго. Сравнение крайних вариантов использует самую раннюю из двух. -/
theorem two_pending_suits :
    let a := overlapExample
    let p := a.history.pair
    let rows := [{buyerFiling p.first .delivery 12 with counts := .pending},
      buyerFiling p.second .delivery 11,{buyerFiling p.first .delivery 10 with counts := .pending}]
    let inspect := fun (fs : List (Filing String String)) =>
      let r := {p.roster with filings := fs}
      (r.assess p.first.matter.file.ref p.give a.cut a.knownThrough,
       r.assess p.second.matter.file.ref p.give a.cut a.knownThrough)
    let resolve := fun answer => rows.map
      (fun x => Filing.resolvePending x p.first.matter.file.ref a.cut a.knownThrough answer)
    let onlyDay := fun day => rows.map (fun x => Filing.resolvePending x p.first.matter.file.ref
      a.cut a.knownThrough (x.filed.day == day))
    let missing := Except.error (Damages.IndividualDelivery.Issue.proof p.roster.thing)
    inspect rows = (missing,missing) ∧
      inspect (resolve true) = (.ok (.preferred none),.ok .anotherCreditor) ∧
      inspect (resolve false) = (.ok .anotherCreditor,.ok (.preferred none)) ∧
      inspect (onlyDay 10) = (.ok (.preferred none),.ok .anotherCreditor) ∧
      inspect (onlyDay 12) = (.ok .anotherCreditor,.ok (.preferred none)) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.InKindConsistency
