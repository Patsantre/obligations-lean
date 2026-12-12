import Audit.PartialOfferDischarge
import Audit.ParagraphReview
import Audit.ReceiptHistory
import Audit.DamageBoundRestriction

namespace Obligations.Audit.DeliveryParagraphs
open Consistency Paragraphs InKindConsistency
open PerformanceInKind

inductive Topic where | facultative | inaction | court | damages

def paragraph : Topic → Paragraph
  | .facultative => ⟨.notion,4⟩
  | .inaction => ⟨.performance,16⟩
  | .court => ⟨.notion,5⟩
  | .damages => ⟨.liability,0⟩

structure Outcome (A : Type) where
  selected : Option (Content A)
  delivery : DeliveryOutcome A
  loss : Damages.Loss × Nat

variable [DecidableEq K] [DecidableEq P] [DecidableEq A]

/-- Номер параграфа, модель, её вход и проекция общего исхода проверяются вместе. -/
def supports (a : Assessment (DeliveryLossHistory K P A) Unit)
    (choice : Assessment (ChoiceConsistency.Inaction A) Unit) (out : Outcome A) (t : Topic) : Prop :=
  let check := fun {H R N C F O : Type} (m : Model H R N C F O) (input : Assessment H R) (o : O) =>
    Specializes m (entry (paragraph t)).statement ∧ Composition.Witness m input o
  match t with
  | .facultative | .inaction => check (ChoiceConsistency.facultative A) choice out.selected
  | .court => check (court P A) ⟨a.history.delivery.toHistory,a.cut,a.knownThrough,()⟩ out.delivery.award
  | .damages => check (FullDamagesConsistency.model K P (K × Nat))
      ⟨a.history.loss,a.cut,a.knownThrough,()⟩ out.loss

private theorem damages_registered (K P : Type) [DecidableEq K] [DecidableEq P] :
    Specializes (FullDamagesConsistency.model K P (K × Nat)) (entry (paragraph .damages)).statement := by
  let args : (entry (paragraph .damages)).schema.Parameters := by
    change (k : Type) × (p : Type) × (_ : DecidableEq k) × (_ : DecidableEq p) × (_ : Type) × PUnit
    exact ⟨K,P,inferInstance,inferInstance,K × Nat,PUnit.unit⟩
  exact (instanceAt (paragraph .damages) args).registered

theorem common_outcome (a : Assessment (DeliveryLossHistory K P A) Unit)
    (valid : (deliveryLossModel K P A).admissible a) (judgment : K)
    (due : PerformanceTerm.Term) (calendar : PerformanceTerm.Calendar)
    (limit : ChoiceTiming.Deadline .debtor) (w : PerformanceTerm.Window)
    (scheduled : due.schedule calendar a.history.delivery.hearing.asOf = .determined w)
    (boundary : a.history.delivery.due = w.last) (pending : a.history.delivery.main = .pending)
    (future : a.history.delivery.hearing.asOf < a.history.delivery.tender.offeredOn) :
    let h := a.history.delivery
    let choice : Assessment (ChoiceConsistency.Inaction A) Unit :=
      ⟨⟨h.terms,due,calendar,limit⟩,⟨h.hearing.asOf,0⟩,⟨h.hearing.asOf,0⟩,()⟩
    ∃ out payment, (∀ t, supports a choice out t) ∧
      Composition.Witness (settledDeliveryModel K P A judgment) a ((out.delivery,out.loss),payment) ∧
      ∀ p, out.delivery.demand p ↔
        (out.selected = some p ∨ (h.hearing.asOf = w.last ∧ p = h.terms.main)) ∧
        ¬ ∃ src, h.hearing.excludesCoercion src := by
  intro h choice
  let d : Assessment (DeliveryHistory K P A) Unit := ⟨h,a.cut,a.knownThrough,()⟩
  obtain ⟨selected,delivery,cw,dw,claims,versions⟩ := inaction_settlement_versions d valid.1
    due calendar limit w scheduled boundary pending future (fun _ : Unit => a) judgment
    (fun _ => rfl) (fun _ => valid)
  obtain ⟨loss,payment,sw,_⟩ := versions ()
  obtain ⟨base,_,_⟩ := (Composition.witness_iff ..).mp sw
  obtain ⟨_,lw,_⟩ := (Composition.witness_iff ..).mp base
  refine ⟨⟨selected,delivery,loss⟩,payment,?_,sw,claims⟩
  intro t
  cases t with
  | facultative => exact ⟨(instanceAt (paragraph .facultative) ⟨A,PUnit.unit⟩).registered,cw⟩
  | inaction => exact ⟨(instanceAt (paragraph .inaction) ⟨A,PUnit.unit⟩).registered,cw⟩
  | court =>
    refine ⟨(instanceAt (paragraph .court) ⟨P,A,PUnit.unit⟩).registered,dw.1.2.2,?_⟩
    intro source _ amount law
    exact dw.2 () () (.award source amount) law
  | damages =>
    exact ⟨damages_registered K P,lw⟩

theorem monetary_findings (a : Assessment (DeliveryLossHistory K P A) Unit)
    (choice : Assessment (ChoiceConsistency.Inaction A) Unit) (out : Outcome A)
    (checked : ∀ t, supports a choice out t) :
    let h := a.history.loss
    out.delivery.award = a.history.delivery.record.accrued a.cut.day ∧
      h.file.assessLoss h.entries a.cut a.knownThrough = .ok out.loss.1 ∧
      out.loss.2 = out.loss.1.net - Damages.sumCredits h.entries .paidDamages := by
  have courtRow := (checked .court).2
  have damagesRow := (checked .damages).2
  exact ⟨courtRow.2 .record () _ rfl,damagesRow.2 () Prod.mk (.valuation _) rfl,
    FullDamagesConsistency.witness_balance _ Prod.mk damagesRow⟩

/-- Любые две полные сверки одних документов дают один результат, в том
числе при пробеле в зачёте судебного платежа. -/
theorem outcome_unique (a : Assessment (DeliveryLossHistory K P A) Unit)
    (choice : Assessment (ChoiceConsistency.Inaction A) Unit) (judgment : K)
    (x y : Outcome A) (hx : ∀ t, supports a choice x t) (hy : ∀ t, supports a choice y t)
    (left : Composition.Witness (settledDeliveryModel K P A judgment) a ((x.delivery,x.loss),px))
    (right : Composition.Witness (settledDeliveryModel K P A judgment) a ((y.delivery,y.loss),py)) :
    x = y ∧ px = py := by
  have one := (hx .facultative).2.1
  have two := (hy .facultative).2.1
  have selected : x.selected = y.selected := by
    rcases one with ⟨late,h⟩ | ⟨waiting,h⟩ <;> rcases two with ⟨late',j⟩ | ⟨waiting',j⟩ <;>
      first | exact h.trans j.symm | contradiction
  have same := settled_delivery_unique judgment a _ _ left right
  simp only [Prod.mk.injEq] at same
  obtain ⟨⟨delivery,loss⟩,payment⟩ := same
  cases x
  cases y
  exact ⟨by congr, payment⟩

/-- Расчёт по календарю, книге исполнения и денежным документам. Ошибка
зачёта судебного платежа сохраняется в соответствующем поле результата. -/
def evaluate (a : Assessment (DeliveryLossHistory K P A) Unit) (judgment : K)
    (due : PerformanceTerm.Term) (calendar : PerformanceTerm.Calendar) :
    Except (Damages.Issue K) (Outcome A × Except (CourtPayment.Issue K) (CourtPayment.Balance P K)) := do
  let h := a.history.delivery
  let day := h.hearing.asOf
  let selected := match due.schedule calendar day with
    | .determined window => if window.last < day then some h.terms.main else none
    | _ => none
  let remaining ← (ScheduleBalance.book h.schedule false).remaining
    (Discharge.Target.ofRef h.schedule.ref) a.cut a.knownThrough
  let receipts ← a.history.loss.file.entries a.cut a.knownThrough
  let loss ← a.history.loss.file.assessLoss receipts a.cut a.knownThrough
  let delivery := DeliveryOutcome.mk (h.hearing.MayDemandInKind h.creditor h.debtor)
    remaining (h.record.accrued a.cut.day)
  let balance := loss.net - Damages.sumCredits receipts .paidDamages
  let payment := CourtPayment.settle h.record h.schedule.ref judgment a.history.loss.file.market.currency
    a.history.loss.file a.cut a.knownThrough
  return (⟨selected,delivery,loss,balance⟩,payment)

theorem evaluate_of_witness (a : Assessment (DeliveryLossHistory K P A) Unit) (judgment : K)
    (due : PerformanceTerm.Term) (calendar : PerformanceTerm.Calendar)
    (limit : ChoiceTiming.Deadline .debtor) (out : Outcome A)
    (receipts : a.history.loss.file.entries a.cut a.knownThrough = .ok a.history.loss.entries)
    (rows : ∀ t, supports a
      ⟨⟨a.history.delivery.terms,due,calendar,limit⟩,⟨a.history.delivery.hearing.asOf,0⟩,
        ⟨a.history.delivery.hearing.asOf,0⟩,()⟩ out t)
    (full : Composition.Witness (settledDeliveryModel K P A judgment) a ((out.delivery,out.loss),payment)) :
    evaluate a judgment due calendar = .ok (out,payment) := by
  let h := a.history.delivery
  let day := h.hearing.asOf
  obtain ⟨base,paid,_⟩ := (Composition.witness_iff ..).mp full
  obtain ⟨del,_,_⟩ := (Composition.witness_iff ..).mp base
  have demand : h.hearing.MayDemandInKind h.creditor h.debtor = out.delivery.demand := by
    funext p
    exact propext (del.2 () () (.demand p _) Iff.rfl)
  have stock := del.2 () () (.balance _) rfl
  change (ScheduleBalance.book h.schedule false).remaining (Discharge.Target.ofRef h.schedule.ref)
    a.cut a.knownThrough = .ok out.delivery.remaining at stock
  have settle := paid.2 () () _ rfl
  change payment = CourtPayment.settle h.record h.schedule.ref judgment a.history.loss.file.market.currency
    a.history.loss.file a.cut a.knownThrough at settle
  obtain ⟨award,loss,balance⟩ := monetary_findings _ _ _ rows
  have possible := (rows .facultative).2.1
  let late := ∃ w, due.schedule calendar day = .determined w ∧ w.last < day
  change (late ∧ out.selected = some h.terms.main) ∨ (¬late ∧ out.selected = none) at possible
  have choice : (match due.schedule calendar day with
      | .determined w => if w.last < day then some h.terms.main else none
      | _ => none) = out.selected := by
    dsimp only [late] at possible
    cases sched : due.schedule calendar day with
    | awaitingEvent | awaitingDemand => exact (by simpa [sched] using possible : out.selected = none).symm
    | determined w =>
      by_cases over : w.last < day
      · simp [over]
        exact (by simpa [sched,over] using possible : out.selected = some h.terms.main).symm
      · simp [over]
        exact (by simpa [sched,over] using possible : out.selected = none).symm
  change out.delivery.award = h.record.accrued a.cut.day at award
  unfold evaluate
  dsimp only
  rw [choice,stock,receipts]
  simp only [bind,Except.bind]
  rw [loss]
  simp only [bind,Except.bind,pure,Except.pure]
  rw [demand,← award,← balance,← settle]

theorem evaluate_exact (a : Assessment (DeliveryLossHistory K P A) Unit)
    (valid : (deliveryLossModel K P A).admissible a) (judgment : K)
    (due : PerformanceTerm.Term) (calendar : PerformanceTerm.Calendar)
    (limit : ChoiceTiming.Deadline .debtor) (w : PerformanceTerm.Window)
    (scheduled : due.schedule calendar a.history.delivery.hearing.asOf = .determined w)
    (boundary : a.history.delivery.due = w.last) (pending : a.history.delivery.main = .pending)
    (future : a.history.delivery.hearing.asOf < a.history.delivery.tender.offeredOn)
    (out : Outcome A) (payment : Except (CourtPayment.Issue K) (CourtPayment.Balance P K)) :
    let h := a.history.delivery
    let choice : Assessment (ChoiceConsistency.Inaction A) Unit :=
      ⟨⟨h.terms,due,calendar,limit⟩,⟨h.hearing.asOf,0⟩,⟨h.hearing.asOf,0⟩,()⟩
    evaluate a judgment due calendar = .ok (out,payment) ↔
      (∀ t, supports a choice out t) ∧
      Composition.Witness (settledDeliveryModel K P A judgment) a ((out.delivery,out.loss),payment) := by
  intro h choice
  have receipts := (FullDamagesConsistency.file_evidence
    (A := K × Nat) ⟨a.history.loss,a.cut,a.knownThrough,()⟩ valid.2).2
  constructor
  · intro read
    obtain ⟨other,paid,rows,full,_⟩ := common_outcome a valid judgment due calendar limit w scheduled boundary pending future
    have same := (evaluate_of_witness a judgment due calendar limit other receipts rows full).symm.trans read
    cases Except.ok.inj same
    exact ⟨rows,full⟩
  · rintro ⟨rows,full⟩
    exact evaluate_of_witness a judgment due calendar limit out receipts rows full

/-- Четыре локальных вывода фиксируют предмет требования, начисление и
убытки. Остаток основной обязанности сверяется с отдельной книгой исполнения. -/
theorem remaining_checked_separately (a : Assessment (DeliveryLossHistory K P A) Unit)
    (choice : Assessment (ChoiceConsistency.Inaction A) Unit) (judgment : K) (out : Outcome A)
    (rows : ∀ t, supports a choice out t)
    (settled : Composition.Witness (settledDeliveryModel K P A judgment) a ((out.delivery,out.loss),payment))
    (remaining : Nat) :
    let other := {out with delivery := {out.delivery with remaining}}
    (∀ t, supports a choice other t) ∧
      ((∃ paid, Composition.Witness (settledDeliveryModel K P A judgment) a
        ((other.delivery,other.loss),paid)) ↔ remaining = out.delivery.remaining) := by
  intro other
  constructor
  · intro t
    cases t with
    | facultative => exact rows .facultative
    | inaction => exact rows .inaction
    | court => exact rows .court
    | damages => exact rows .damages
  · constructor
    · rintro ⟨paid,w⟩
      have same := settled_delivery_unique judgment a _ _ w settled
      exact congrArg (fun result => result.1.1.remaining) same
    · rintro rfl
      exact ⟨payment,settled⟩

section
private def exampleTotals (a : Assessment (DeliveryLossHistory String String String) Unit) :=
  (evaluate a "акт 1" (.fixed ⟨5,5,by decide⟩) {}).map fun (out,payment) =>
    (out.selected == some a.history.delivery.terms.main,out.delivery.remaining,out.delivery.award,
      out.loss.2,payment.map (fun (b : CourtPayment.Balance String String) => b.unpaid))

example : exampleTotals partialCourtCase = .ok (true,0,10,30,.ok 6) ∧
    exampleTotals earlyCourtCase = .ok (true,0,10,30,.error (.exceedsAccrued ⟨20,24⟩)) :=
  ⟨rfl,rfl⟩

example (entries : List (Damages.Receipt String String)) :
    let a := partialCourtCase
    exampleTotals {a with history := {a.history with loss := {a.history.loss with entries}}} =
      .ok (true,0,10,30,.ok 6) := rfl
end

/-- В том же деле проверяется зарегистрированная модель гл. 5 § 7.
При установленном старшинстве предмет, суммы и платёж из исходной
сверки сохраняются в совместном исходе двух покупателей. -/
theorem priority_extends (a : Assessment (CompetingHistory K P A) Unit) (judgment : K)
    (valid : (competingDeliveryModel K P A judgment).admissible a)
    (out : Outcome A) (paid : Composition.Witness (settledDeliveryModel K P A judgment)
      ⟨a.history.caseFile,a.cut,a.knownThrough,()⟩ ((out.delivery,out.loss),payment)) :
    Specializes (IndividualThingConsistency.model K P A) (entry ⟨.liability,6⟩).statement ∧
    ∃ rank, Composition.Witness (competingDeliveryModel K P A judgment) a
        (((out.delivery,out.loss),payment),rank) ∧
      Composition.Witness (IndividualThingConsistency.model K P A)
        ⟨a.history.pair,a.cut,a.knownThrough,()⟩ rank ∧
      ¬rank.2 false ∧ (a.history.caseFile.delivery.hearing.asOf = a.cut.day →
        (rank.2 true ↔ out.delivery.demand a.history.caseFile.delivery.terms.main)) := by
  constructor
  · repeat first | exact .direct | apply Specializes.typeArg | apply Specializes.arg
  obtain ⟨⟨actual,rank⟩,joint⟩ := competing_delivery_realizable judgment a valid
  obtain ⟨settled,r,agree⟩ := (Composition.witness_iff ..).mp joint
  cases settled_delivery_unique judgment _ actual _ settled paid
  exact ⟨rank,joint,r,agree.2.1,agree.2.2.2⟩

/-- Одна сверка четырёх записей при любом комплекте доказательств
старшинства. Установленная очередь добавляет пятую запись; при открытой
очереди отдельная модель сохраняет пробел по каждому покупателю. -/
theorem common_with_priority (a : Assessment (CompetingHistory K P A) Unit)
    (judgment : K) (due : PerformanceTerm.Term) (calendar : PerformanceTerm.Calendar)
    (limit : ChoiceTiming.Deadline .debtor) (w : PerformanceTerm.Window)
    (valid : (deliveryLossModel K P A).admissible ⟨a.history.caseFile,a.cut,a.knownThrough,()⟩)
    (scheduled : due.schedule calendar a.history.caseFile.delivery.hearing.asOf = .determined w)
    (boundary : a.history.caseFile.delivery.due = w.last)
    (pending : a.history.caseFile.delivery.main = .pending)
    (future : a.history.caseFile.delivery.hearing.asOf < a.history.caseFile.delivery.tender.offeredOn) :
    let file : Assessment (DeliveryLossHistory K P A) Unit := ⟨a.history.caseFile,a.cut,a.knownThrough,()⟩
    let pair : Assessment (Damages.IndividualDelivery.PriorityPair K P A) Unit :=
      ⟨a.history.pair,a.cut,a.knownThrough,()⟩
    let h := file.history.delivery
    let choice : Assessment (ChoiceConsistency.Inaction A) Unit :=
      ⟨⟨h.terms,due,calendar,limit⟩,⟨h.hearing.asOf,0⟩,⟨h.hearing.asOf,0⟩,()⟩
    ∃ out payment, (∀ t, supports file choice out t) ∧
      Composition.Witness (settledDeliveryModel K P A judgment) file ((out.delivery,out.loss),payment) ∧
      ((IndividualThingConsistency.model K P A).admissible pair →
        ∃ rank, Composition.Witness (competingDeliveryModel K P A judgment) a
          (((out.delivery,out.loss),payment),rank) ∧ ¬rank.2 false ∧
          (h.hearing.asOf = a.cut.day → (rank.2 true ↔ out.delivery.demand h.terms.main))) ∧
      ((IndividualThingConsistency.openPriority K P A).admissible pair →
        ∃ status, Composition.Witness (IndividualThingConsistency.openPriority K P A) pair status ∧
          ∀ side, status side = .priorityOpen ∧ (IndividualThingConsistency.openPriority K P A).gap pair side) := by
  intro file pair h choice
  obtain ⟨out,payment,all,sw,_⟩ := common_outcome file valid judgment due calendar limit w scheduled boundary pending future
  refine ⟨out,payment,all,sw,?_,?_⟩
  · intro known
    obtain ⟨_,r,joint,_,second,first⟩ := priority_extends a judgment ⟨⟨valid,trivial⟩,known⟩ out sw
    exact ⟨r,joint,second,first⟩
  · intro unknown
    obtain ⟨status,checked⟩ := IndividualThingConsistency.open_priority_realizable pair unknown
    exact ⟨status,checked,fun side => ⟨checked.1 side,trivial⟩⟩

/-- Книга исполнения различает моменты внутри дня. Судебное требование
в натуре оценивается по дню и учитывает полное исполнение за весь этот день. -/
theorem first_hearing_at_cut (a : Assessment (DeliveryLossHistory K P A) Unit) (judgment : K)
    (out : Outcome A) (paid : Composition.Witness (settledDeliveryModel K P A judgment)
      a ((out.delivery,out.loss),payment)) :
    let h := a.history.delivery.hearing
    let d := h.obligation
    ({h with asOf := a.cut.day}).MayDemandInKind d.duty.creditor d.duty.debtor d.duty.content ↔
      d.dueDay ≤ a.cut.day ∧ out.delivery.remaining = 1 ∧
      (∀ e, d.history = .fulfilled e → e.day ≠ a.cut.day) ∧ ¬ ∃ src, h.excludesCoercion src := by
  intro h d
  obtain ⟨base,_,_⟩ := (Composition.witness_iff ..).mp paid
  obtain ⟨delivery,_,_⟩ := (Composition.witness_iff ..).mp base
  have stock := delivery.1.2.1
  change out.delivery.remaining = (match d.history with
    | .pending => 1
    | .fulfilled e => if a.cut.before ⟨e.day,a.history.delivery.order⟩ then 1 else 0) at stock
  rw [stock]
  simp only [Case.MayDemandInKind,Case.BasisForCoercion,Obligation.MatchesClaim,true_and]
  change (d.DueAndOutstanding a.cut.day ∧ _) ↔ _
  cases hist : d.history with
  | pending => simp [DatedDuty.DueAndOutstanding,hist]
  | fulfilled e =>
    by_cases earlier : a.cut.day < e.day
    · simp [DatedDuty.DueAndOutstanding,hist,Surety.Moment.before,earlier,Nat.ne_of_gt earlier,and_assoc]
    · by_cases same : e.day = a.cut.day
      · simp [DatedDuty.DueAndOutstanding,hist,earlier,same]
      · have later : e.day < a.cut.day := by omega
        simp [DatedDuty.DueAndOutstanding,hist,Surety.Moment.before,earlier,same,Ne.symm same,later]

/-- Любое число претендентов. Статус данного требования считывается из
реестра и сопоставляется с книгой по тому же обязательству на любом срезе. -/
theorem roster_at_any_moment (a : Assessment (DeliveryLossHistory K P A) Unit) (judgment : K)
    (out : Outcome A) (paid : Composition.Witness (settledDeliveryModel K P A judgment)
      a ((out.delivery,out.loss),payment))
    (roster : Damages.IndividualDelivery.Roster K P A) (claim : Damages.IndividualDelivery.Claim K P A)
    (give : Damages.IndividualDelivery.Right → K → Option A)
    (hearing : claim.matter.performance = a.history.delivery.hearing)
    (file : claim.matter.file = a.history.loss.file) :
    let h := a.history.delivery.hearing
    roster.MayObtain claim give a.cut a.knownThrough ↔
      claim ∈ roster.claims ∧ (∃ holder, roster.assess a.history.loss.file.ref give a.cut a.knownThrough =
        .ok (.preferred holder)) ∧ h.obligation.dueDay ≤ a.cut.day ∧ out.delivery.remaining = 1 ∧
        (∀ e, h.obligation.history = .fulfilled e → e.day ≠ a.cut.day) ∧ ¬ ∃ src, h.excludesCoercion src := by
  intro h
  unfold Damages.IndividualDelivery.Roster.MayObtain
  simp only [hearing,file]
  exact and_congr_right (fun _ => and_congr_right (fun _ => first_hearing_at_cut a judgment out paid))

/-- При пересечении интервалов возникновения требований результат по искам
и остаток из книги исполнения проверяются на одних материалах дела. -/
theorem filing_delivery_at_cut (a : Assessment (CompetingHistory K P A) Unit) (judgment : K)
    (due : PerformanceTerm.Term) (calendar : PerformanceTerm.Calendar)
    (limit : ChoiceTiming.Deadline .debtor) (w : PerformanceTerm.Window)
    (valid : (deliveryLossModel K P A).admissible ⟨a.history.caseFile,a.cut,a.knownThrough,()⟩)
    (scheduled : due.schedule calendar a.history.caseFile.delivery.hearing.asOf = .determined w)
    (boundary : a.history.caseFile.delivery.due = w.last)
    (pending : a.history.caseFile.delivery.main = .pending)
    (future : a.history.caseFile.delivery.hearing.asOf < a.history.caseFile.delivery.tender.offeredOn)
    (filings : (IndividualThingConsistency.filingsModel K P A).admissible
      ⟨⟨a.history.pair,firstSuit,secondSuit⟩,a.cut,a.knownThrough,()⟩) :
    let file : Assessment (DeliveryLossHistory K P A) Unit := ⟨a.history.caseFile,a.cut,a.knownThrough,()⟩
    let suits : Assessment (IndividualThingConsistency.FilingHistory K P A) Unit :=
      ⟨⟨a.history.pair,firstSuit,secondSuit⟩,a.cut,a.knownThrough,()⟩
    let h := a.history.caseFile.delivery.hearing
    ∃ out payment rank, evaluate file judgment due calendar = .ok (out,payment) ∧
      Composition.Witness (IndividualThingConsistency.filingsModel K P A) suits rank ∧
      ((rank true).2 ↔ (∃ holder : Option P, Damages.IndividualDelivery.filingPriority firstSuit secondSuit = .preferred holder) ∧
        h.obligation.dueDay ≤ a.cut.day ∧ out.delivery.remaining = 1 ∧
        (∀ e, h.obligation.history = .fulfilled e → e.day ≠ a.cut.day) ∧ ¬ ∃ src, h.excludesCoercion src) := by
  intro file suits h
  obtain ⟨out,payment,rows,paid,_⟩ := common_outcome file valid judgment due calendar limit w scheduled boundary pending future
  obtain ⟨rank,checked⟩ := IndividualThingConsistency.filings_jointly_realizable suits filings
  refine ⟨out,payment,rank,(evaluate_exact file valid judgment due calendar limit w scheduled boundary pending future ..).mpr ⟨rows,paid⟩,checked,?_⟩
  have rule := checked.1 true
  have status : (rank true).1 = Damages.IndividualDelivery.filingPriority firstSuit secondSuit := rule.1
  have duty := rule.2
  let hearing := a.history.pair.first.matter.performance
  change (rank true).2 ↔ (∃ holder, (rank true).1 = .preferred holder) ∧
    ({hearing with asOf := a.cut.day}).MayDemandInKind hearing.obligation.duty.creditor
      hearing.obligation.duty.debtor hearing.obligation.duty.content at duty
  dsimp only [hearing] at duty
  rw [a.history.sameHearing,status] at duty
  exact duty.trans (and_congr_right fun _ => first_hearing_at_cut file judgment out paid)

example :
    let a := partialCourtCase
    let h := a.history.delivery.hearing
    let remaining := fun order =>
      (evaluate {a with cut := ⟨15,order⟩} "акт 1" (.fixed ⟨5,5,by decide⟩) {}).map
        (fun o => o.1.delivery.remaining)
    remaining 23 = .ok 1 ∧ remaining 24 = .ok 0 ∧
      ¬ ({h with asOf := 15}).MayDemandInKind h.obligation.duty.creditor h.obligation.duty.debtor h.obligation.duty.content := by
  refine ⟨rfl,rfl,?_⟩
  intro obtainThing
  exact (Nat.lt_irrefl 15) obtainThing.2.1.2

/-- На одном реестре и одном срезе две ветви исключают друг друга:
по первому покупателю обычный расчёт возвращает разные решения. -/
theorem priority_domains_disjoint (pair : Assessment (Damages.IndividualDelivery.PriorityPair K P A) Unit)
    (fixed : (IndividualThingConsistency.model K P A).admissible pair) :
    ¬ (IndividualThingConsistency.openPriority K P A).admissible pair := by
  intro unresolved
  have known := (pair.history.priority pair.cut pair.knownThrough fixed).1
  have unknown := (pair.history.open_without_filings pair.cut pair.knownThrough unresolved.1 unresolved.2).1
  rw [known] at unknown
  cases unknown

/-- Первый иск спорен, второй подтверждён. Для возможности получить вещь
проверяются и отдельное решение реестра, и условия понуждения по второму
обязательству на тот же день. Ошибка доказательств сохраняется явно. -/
theorem disputed_obtaining (pair : Damages.IndividualDelivery.PriorityPair K P A)
    (cut known possible confirmed : Surety.Moment) (overlap : pair.overlapping cut known)
    (first : pair.roster.firstFiling pair.first.matter.file.ref cut known = .ok (none,some possible))
    (second : pair.roster.firstFiling pair.second.matter.file.ref cut known = .ok (some confirmed,none)) :
    let read := fun (c : Damages.IndividualDelivery.Claim K P A) =>
      pair.roster.assess c.matter.file.ref pair.give cut known
    let hearing := pair.second.matter.performance
    let duty := hearing.obligation.duty
    ¬ pair.roster.MayObtain pair.first pair.give cut known ∧
      (pair.roster.MayObtain pair.second pair.give cut known ↔ confirmed.before possible = true ∧
        ({hearing with asOf := cut.day}).MayDemandInKind duty.creditor duty.debtor duty.content) ∧
      (confirmed.before possible = false ↔ read pair.first = .error (.proof pair.roster.thing) ∧
        read pair.second = .error (.proof pair.roster.thing)) := by
  intro read hearing duty
  obtain ⟨left,right⟩ := pair.disputed_filing cut known overlap possible confirmed first second
  have member : pair.second ∈ pair.roster.claims := by
    rcases overlap.1 with h | h <;> simp [h]
  cases order : confirmed.before possible <;>
    simp [order] at left right <;>
    simp [read,Damages.IndividualDelivery.Roster.MayObtain,left,right,member,order,hearing,duty]

open Damages.IndividualDelivery

/-- Подтверждённая возможность получить вещь на спорной выписке
равносильна её сохранению в обеих проверенных версиях этой записи. -/
theorem disputed_obtaining_both_versions (p : PriorityPair K P A)
    (cut known possible confirmed : Surety.Moment) (overlap : p.overlapping cut known)
    (first : p.roster.firstFiling p.first.matter.file.ref cut known = .ok (none,some possible))
    (second : p.roster.firstFiling p.second.matter.file.ref cut known = .ok (some confirmed,none))
    (rows : Bool → List (Filing K P))
    (resolved : ∀ counts, let roster := {p.roster with filings := rows counts}
      roster.firstFiling p.first.matter.file.ref cut known =
        .ok ((if counts then some possible else none),none) ∧
      roster.firstFiling p.second.matter.file.ref cut known = .ok (some confirmed,none)) :
    ∀ c ∈ p.roster.claims, p.roster.MayObtain c p.give cut known ↔
      ∀ counts, ({p.roster with filings := rows counts}).MayObtain c p.give cut known := by
  let version := fun b => {p with roster := {p.roster with filings := rows b}}
  have results (b : Bool) := (version b).by_filings cut known overlap _ _ (resolved b).1 (resolved b).2
  obtain ⟨left,right⟩ := p.disputed_filing cut known overlap possible confirmed first second
  have yes := results true
  have no := results false
  dsimp [version] at yes no
  intro c mem
  have member : c = p.first ∨ c = p.second := by
    rcases overlap.1 with h | h <;> simpa [h,List.mem_cons,or_comm] using mem
  have both (f : Bool → Prop) : (∀ b, f b) ↔ f true ∧ f false :=
    ⟨fun all => ⟨all true,all false⟩,fun h b => by cases b <;> first | exact h.1 | exact h.2⟩
  rw [both]
  rcases member with rfl | rfl <;>
    cases later : confirmed.before possible <;> cases earlier : possible.before confirmed <;>
    first
    | exfalso; simp [Surety.Moment.before] at later earlier; omega
    | simp [Roster.MayObtain,mem,left,right,yes.1,yes.2,no.1,no.2,filingPriority,later,earlier]

/-- Факты самостоятельного требования об убытках от просрочки. -/
structure DelayLossEvidence (c : Claim K P A) (cut known : Surety.Moment) where
  history : FullDamagesConsistency.History K P
  file : history.file = c.matter.file
  valid : (FullDamagesConsistency.model K P (K × Nat)).admissible ⟨history,cut,known,()⟩
  liable : c.matter.breach = ⟨c.matter.file.ref,.liable⟩
  contract : c.matter.contract = c.matter.file.ref.contract
  duty : c.matter.principalDuty = c.matter.file.ref.duty
  choice : c.damagesInstead = none
  heads : c.substituteHeads = []
  payments : c.substitutePayments = []
  terms : c.matter.sanction.usesFiledTerms c.matter.lossRule
    (c.matter.lossChoices.getD ⟨c.matter.file.completeThrough,[]⟩) = true

def awardPosition (award : Damages.Award P B) : Damages.Loss × Nat :=
  (⟨award.actual,award.profit,award.restored,award.furtherReduction404⟩,award.damages)

private def delayAwardAgrees (r : Roster K P A) (c : Claim K P A) (cut known : Surety.Moment)
    (award : Damages.Award P (K × Nat)) :=
  (∀ rows : List (Filing K P), ({r with filings := rows}).money c.matter.file.ref cut known Prod.mk = .ok award) ∧
  award.damagesDuty = Money.paymentDuty c.matter.file.ref.debtor c.matter.file.ref.creditor
    (Prod.mk c.matter.file.market.currency) award.damages

/-- Денежный расчёт для одной записи в реестре произвольного размера.
Остальные требования могут относиться к тому же кредитору. -/
theorem delay_loss_for_ref (r : Roster K P A) (c : Claim K P A) (cut known : Surety.Moment)
    (lookup : r.claimRecords c.matter.file.ref = [c]) (debtor : c.matter.file.ref.debtor = r.debtor)
    (clock : known.before cut = false) (complete : r.completeThrough.before cut = false)
    (e : DelayLossEvidence c cut known) :
    ∃ award, Composition.Witness (FullDamagesConsistency.model K P (K × Nat))
      ⟨e.history,cut,known,()⟩ (awardPosition award) ∧
      (∀ rows : List (Filing K P), ({r with filings := rows}).money c.matter.file.ref cut known Prod.mk = .ok award) ∧
      award.damagesDuty = Money.paymentDuty c.matter.file.ref.debtor c.matter.file.ref.creditor
        (Prod.mk c.matter.file.market.currency) award.damages := by
  let a : Assessment (FullDamagesConsistency.History K P) Unit := ⟨e.history,cut,known,()⟩
  obtain ⟨loss,lw⟩ := FullDamagesConsistency.damages_realizable (A := K × Nat) a e.valid
  obtain ⟨award,read,balance,_⟩ := lw.2 () Prod.mk (.award _) rfl
  have duty := FullDamagesConsistency.damages_duty_for_balance e.history cut known Prod.mk e.valid award read
  have file : e.history.file = c.matter.file := e.file
  have horizon := (FullDamagesConsistency.file_evidence a e.valid).1
  change e.history.file.completeThrough.before cut = false at horizon
  change e.history.file.award (some ⟨e.history.file.ref,.liable⟩) cut known Prod.mk = .ok award at read
  have actual := Except.ok.inj (read.symm.trans (FullDamagesConsistency.full_award e.history cut known Prod.mk e.valid))
  have position : loss = awardPosition award := by
    apply Prod.ext
    · rw [actual]; exact lw.1.1
    · exact balance.symm
  rw [file] at horizon read duty
  have independent := r.money_independent c cut known Prod.mk lookup debtor clock complete horizon
    (congrArg Damages.Breach.ref e.liable) e.contract e.duty e.choice e.heads e.payments
  refine ⟨award,position ▸ lw,?_,duty⟩
  intro _
  change r.money c.matter.file.ref cut known Prod.mk = .ok award
  simp [independent,Damages.PenaltyRecovery.award,e.terms,e.liable,read,pure,Except.pure,bind,Except.bind,Except.mapError]

/-- Материалы нескольких требований об убытках от просрочки по одной вещи.
Один индекс обозначает одно применение гл. 5 § 1. -/
structure DelayLossRegister (I K P A : Type) where
  roster : Roster K P A
  claim : I → Claim K P A
  history : I → FullDamagesConsistency.History K P

private def delayLossPart (I K P A : Type) [DecidableEq K] [DecidableEq P] (i : I) :
    Family.Part (DelayLossRegister I K P A) Unit (I → Damages.Award P (K × Nat)) :=
  Family.part (FullDamagesConsistency.model K P (K × Nat)) ⟨fun h => h.history i,id⟩
    (fun awards => awardPosition (awards i))

private def delayDomain (a : Assessment (DelayLossRegister I K P A) Unit) : Prop :=
  a.knownThrough.before a.cut = false ∧ a.history.roster.completeThrough.before a.cut = false ∧
      ∀ i, let c := a.history.claim i
        a.history.roster.claimRecords c.matter.file.ref = [c] ∧ c.matter.file.ref.debtor = a.history.roster.debtor ∧
        ∃ e : DelayLossEvidence c a.cut a.knownThrough, e.history = a.history.history i

private def delayPossible (a : Assessment (DelayLossRegister I K P A) Unit)
    (awards : I → Damages.Award P (K × Nat)) : Prop :=
  ∀ i, delayAwardAgrees a.history.roster (a.history.claim i) a.cut a.knownThrough (awards i)

def delayLossFamily (I K P A : Type) [DecidableEq K] [DecidableEq P] :=
  Family.model (delayLossPart I K P A) delayDomain delayPossible

theorem delay_family_realizable : JointlyRealizable (delayLossFamily I K P A) := by
  intro a valid
  obtain ⟨clock,complete,each⟩ := valid
  have one (i : I) : ∃ award, Composition.Witness (FullDamagesConsistency.model K P (K × Nat))
      ⟨a.history.history i,a.cut,a.knownThrough,()⟩ (awardPosition award) ∧
      delayAwardAgrees a.history.roster (a.history.claim i) a.cut a.knownThrough award := by
    obtain ⟨lookup,debtor,e,eq⟩ := each i
    have answer := delay_loss_for_ref a.history.roster (a.history.claim i) a.cut a.knownThrough
      lookup debtor clock complete e
    rw [eq] at answer
    exact answer
  let awards := fun i => (one i).choose
  refine ⟨awards,(Family.witness_iff ..).mpr ⟨fun i => (one i).choose_spec.2,?_⟩⟩
  exact fun i _ => (one i).choose_spec.1

theorem delay_family_same_ref (a : Assessment (DelayLossRegister I K P A) Unit)
    (left : Composition.Witness (delayLossFamily I K P A) a x)
    (right : Composition.Witness (delayLossFamily I K P A) a y) (i j : I)
    (same : (a.history.claim i).matter.file.ref = (a.history.claim j).matter.file.ref) :
    x i = y j := by
  have first := (left.1.1 i).1 a.history.roster.filings
  have second := (right.1.1 j).1 a.history.roster.filings
  rw [same] at first
  exact Except.ok.inj (first.symm.trans second)

theorem delay_family_registered (i : I) :
    Specializes (delayLossPart I K P A i).localModel (entry ⟨.liability,0⟩).statement :=
  damages_registered K P

def delayApplications (I K P A : Type) [DecidableEq K] [DecidableEq P] :
    ParagraphSources.Applications I (DelayLossRegister I K P A) Unit (I → Damages.Award P (K × Nat)) :=
  ⟨fun _ => ⟨.liability,0⟩,delayLossPart I K P A,delay_family_registered⟩

def delayByParagraph (I K P A : Type) [DecidableEq K] [DecidableEq P] :=
  Family.model (delayApplications I K P A).atParagraph delayDomain delayPossible

theorem delay_by_paragraph_realizable : JointlyRealizable (delayByParagraph I K P A) :=
  ((delayApplications I K P A).joint_iff delayDomain delayPossible).mpr delay_family_realizable

theorem delay_by_paragraph_same_ref (a : Assessment (DelayLossRegister I K P A) Unit)
    (left : Composition.Witness (delayByParagraph I K P A) a x)
    (right : Composition.Witness (delayByParagraph I K P A) a y) (i j : I)
    (same : (a.history.claim i).matter.file.ref = (a.history.claim j).matter.file.ref) :
    x i = y j :=
  delay_family_same_ref a (((delayApplications I K P A).witness_iff delayDomain delayPossible a x).mp left)
    (((delayApplications I K P A).witness_iff delayDomain delayPossible a y).mp right) i j same

/-- Сверка для реестра, где по данной вещи проверяются полные убытки
от просрочки по всем требованиям. Записи по другим вещам не входят в охват. -/
def missingDelayClaims (book : DelayLossRegister I K P A) (indices : List I) :=
  book.roster.claims.filter fun c => c.thing == book.roster.thing &&
    !(indices.any fun i => (book.claim i).matter.file.ref == c.matter.file.ref)

theorem missing_delay_exact (book : DelayLossRegister I K P A) (indices : List I)
    (cut known : Surety.Moment)
    (valid : (delayLossFamily I K P A).admissible ⟨book,cut,known,()⟩) (c : Claim K P A) :
    c ∈ missingDelayClaims book indices ↔ c ∈ book.roster.claims ∧ c.thing = book.roster.thing ∧
      ¬ ∃ i ∈ indices, book.claim i = c := by
  have identify (mem : c ∈ book.roster.claims) (thing : c.thing = book.roster.thing)
      (i : I) : (book.claim i).matter.file.ref = c.matter.file.ref ↔ book.claim i = c := by
    refine ⟨fun ref => ?_,fun eq => by rw [eq]⟩
    have row : c ∈ book.roster.claimRecords (book.claim i).matter.file.ref :=
      List.mem_filter.mpr ⟨mem,by simp [thing,ref]⟩
    have unique : book.roster.claimRecords (book.claim i).matter.file.ref = [book.claim i] :=
      (valid.2.2 i).1
    rw [unique] at row
    simpa [List.mem_cons,eq_comm] using row
  simp only [missingDelayClaims,List.mem_filter,Bool.and_eq_true,beq_iff_eq,
    Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true]
  apply and_congr_right
  intro mem
  apply and_congr_right
  intro thing
  simp [identify mem thing]

/-- Успешная сверка даёт присуждение для каждой исходной записи. -/
theorem delay_roster_covered (book : DelayLossRegister I K P A) (indices : List I)
    (cut known : Surety.Moment)
    (valid : (delayLossFamily I K P A).admissible ⟨book,cut,known,()⟩)
    (complete : missingDelayClaims book indices = []) :
    ∃ awards, Composition.Witness (delayByParagraph I K P A) ⟨book,cut,known,()⟩ awards ∧
      ∀ c ∈ book.roster.claims, c.thing = book.roster.thing →
        ∃ i ∈ indices, book.claim i = c ∧
          Composition.Witness (FullDamagesConsistency.model K P (K × Nat))
            ⟨book.history i,cut,known,()⟩ (awardPosition (awards i)) ∧
          ∀ rows : List (Filing K P), ({book.roster with filings := rows}).money c.matter.file.ref
            cut known Prod.mk = .ok (awards i) := by
  obtain ⟨awards,w⟩ := delay_family_realizable ⟨book,cut,known,()⟩ valid
  refine ⟨awards,((delayApplications I K P A).witness_iff delayDomain delayPossible _ _).mpr w,?_⟩
  intro c mem thing
  have found : ∃ i ∈ indices, book.claim i = c := by
    apply Classical.byContradiction
    intro absent
    have bad := (missing_delay_exact book indices cut known valid c).mpr ⟨mem,thing,absent⟩
    rw [complete] at bad
    cases bad
  obtain ⟨i,listed,rfl⟩ := found
  exact ⟨i,listed,rfl,((Family.witness_iff ..).mp w).2 i trivial,(w.1.1 i).1⟩

/-- Даже исчерпывающий перебор индексов может пропустить все требования
исходной выписки. Прежняя проверка допустимости допускает пустой индекс. -/
theorem empty_index_omits_claim (r : Roster K P A) (c : Claim K P A)
    (mem : c ∈ r.claims) (thing : c.thing = r.thing)
    (cut known : Surety.Moment) (clock : known.before cut = false)
    (complete : r.completeThrough.before cut = false) :
    let book : DelayLossRegister Empty K P A := ⟨r,Empty.elim,Empty.elim⟩
    let a : Assessment (DelayLossRegister Empty K P A) Unit := ⟨book,cut,known,()⟩
    (∀ i : Empty, i ∈ ([] : List Empty)) ∧ (delayByParagraph Empty K P A).admissible a ∧
      (∃ awards, Composition.Witness (delayByParagraph Empty K P A) a awards) ∧
      c ∈ missingDelayClaims book [] := by
  intro book a
  have valid : (delayLossFamily Empty K P A).admissible a := ⟨clock,complete,fun i => Empty.elim i⟩
  exact ⟨fun i => Empty.elim i,valid,delay_by_paragraph_realizable a valid,
    (missing_delay_exact book [] cut known valid c).mpr ⟨mem,thing,fun ⟨i,_⟩ => Empty.elim i⟩⟩

/-- Сверка на стыке двух моделей. На одном срезе один файл задаёт одну
оценку потерь и один остаток как в деле о передаче, так и в общем реестре. -/
theorem delay_register_delivery_agree (a : Assessment (DeliveryLossHistory K P A) Unit)
    (book : DelayLossRegister I K P A) (i : I) (judgment : K) (out : Outcome A)
    (valid : (deliveryLossModel K P A).admissible a)
    (scope : (delayLossFamily I K P A).admissible ⟨book,a.cut,a.knownThrough,()⟩)
    (paid : Composition.Witness (settledDeliveryModel K P A judgment) a ((out.delivery,out.loss),payment))
    (rows : Composition.Witness (delayLossFamily I K P A) ⟨book,a.cut,a.knownThrough,()⟩ awards)
    (file : (book.claim i).matter.file = a.history.loss.file) : awardPosition (awards i) = out.loss := by
  obtain ⟨base,_,_⟩ := (Composition.witness_iff ..).mp paid
  obtain ⟨_,delivery,_⟩ := (Composition.witness_iff ..).mp base
  have indexed := ((Family.witness_iff ..).mp rows).2 i trivial
  change Composition.Witness (FullDamagesConsistency.model K P (K × Nat))
    ⟨book.history i,a.cut,a.knownThrough,()⟩ (awardPosition (awards i)) at indexed
  obtain ⟨_,_,e,history⟩ := scope.2.2 i
  have sameFile : (book.history i).file = a.history.loss.file := history ▸ e.file.trans file
  have source := (FullDamagesConsistency.file_evidence (A := K × Nat)
    ⟨a.history.loss,a.cut,a.knownThrough,()⟩ valid.2).2
  have target := (FullDamagesConsistency.file_evidence _ e.valid).2
  change e.history.file.entries a.cut a.knownThrough = .ok e.history.entries at target
  rw [history,sameFile] at target
  have entries := Except.ok.inj (target.symm.trans source)
  have read := indexed.2 () Prod.mk (.valuation _) rfl
  change (book.history i).file.assessLoss (book.history i).entries a.cut a.knownThrough = _ at read
  rw [sameFile,entries] at read
  have value := Except.ok.inj (read.symm.trans (delivery.2 () Prod.mk (.valuation _) rfl))
  apply Prod.ext value
  have first := FullDamagesConsistency.witness_balance _ Prod.mk indexed
  have second := FullDamagesConsistency.witness_balance _ Prod.mk delivery
  change (awardPosition (awards i)).2 = (awardPosition (awards i)).1.net -
    Damages.sumCredits (book.history i).entries .paidDamages at first
  rw [value,entries] at first
  exact first.trans second.symm

/-- В двух версиях материалов совпадение оценки и остатка допускает
разные платежи сверх полностью погашенных убытков. -/
theorem delay_register_versions_exact (a : Assessment (DeliveryLossHistory K P A) Unit)
    (book : DelayLossRegister I K P A) (i : I) (judgment : K) (out : Outcome A)
    (paid : Composition.Witness (settledDeliveryModel K P A judgment) a ((out.delivery,out.loss),payment))
    (rows : Composition.Witness (delayLossFamily I K P A) ⟨book,a.cut,a.knownThrough,()⟩ awards) :
    let l := book.history i
    let r := a.history.loss
    awardPosition (awards i) = out.loss ↔
      l.amount = r.amount ∧ max l.trading.shortfall l.gain = max r.trading.shortfall r.gain ∧
      min l.amount (Damages.sumCredits l.entries (.restored l.property)) =
        min r.amount (Damages.sumCredits r.entries (.restored r.property)) ∧
      min out.loss.1.net (Damages.sumCredits l.entries .paidDamages) =
        min out.loss.1.net (Damages.sumCredits r.entries .paidDamages) := by
  intro l r
  obtain ⟨base,_,_⟩ := (Composition.witness_iff ..).mp paid
  obtain ⟨_,right,_⟩ := (Composition.witness_iff ..).mp base
  have left := ((Family.witness_iff ..).mp rows).2 i trivial
  change Composition.Witness (FullDamagesConsistency.model K P (K × Nat))
    ⟨l,a.cut,a.knownThrough,()⟩ (awardPosition (awards i)) at left
  change Composition.Witness (FullDamagesConsistency.model K P (K × Nat))
    ⟨r,a.cut,a.knownThrough,()⟩ out.loss at right
  have values : (awardPosition (awards i)).1 = out.loss.1 ↔
      l.amount = r.amount ∧ max l.trading.shortfall l.gain = max r.trading.shortfall r.gain ∧
        min l.amount (Damages.sumCredits l.entries (.restored l.property)) =
        min r.amount (Damages.sumCredits r.entries (.restored r.property)) := by
    rw [left.1.1,right.1.1]
    simp only [Damages.Loss.mk.injEq,and_true]
    rfl
  have lb := FullDamagesConsistency.witness_balance _ Prod.mk left
  have rb := FullDamagesConsistency.witness_balance _ Prod.mk right
  change (awardPosition (awards i)).2 = (awardPosition (awards i)).1.net - Damages.sumCredits l.entries .paidDamages at lb
  change out.loss.2 = out.loss.1.net - Damages.sumCredits r.entries .paidDamages at rb
  constructor
  · intro same
    have val := congrArg Prod.fst same
    have bal := congrArg Prod.snd same
    rw [val] at lb
    obtain ⟨amount,profit,restored⟩ := values.mp val
    exact ⟨amount,profit,restored,by omega⟩
  · rintro ⟨amount,profit,restored,credits⟩
    have val := values.mpr ⟨amount,profit,restored⟩
    apply Prod.ext val
    rw [val] at lb
    omega

/-- При равных остатках и одном идентификаторе совпадение денежной
обязанности требует совпадения валюты, пока есть что платить. -/
theorem delay_register_currency_exact (a : Assessment (DeliveryLossHistory K P A) Unit)
    (book : DelayLossRegister I K P A) (i : I) (out : Outcome A)
    (rows : Composition.Witness (delayLossFamily I K P A) ⟨book,a.cut,a.knownThrough,()⟩ awards)
    (ref : (book.claim i).matter.file.ref = a.history.loss.file.ref)
    (balance : (awards i).damages = out.loss.2) :
    let f := a.history.loss.file
    (awards i).damagesDuty = Money.paymentDuty f.ref.debtor f.ref.creditor
        (Prod.mk f.market.currency) out.loss.2 ↔
      out.loss.2 = 0 ∨ (book.claim i).matter.file.market.currency = f.market.currency := by
  intro f
  rw [(rows.1.1 i).2,ref,balance]
  by_cases zero : out.loss.2 = 0 <;> simp [Money.paymentDuty,zero,f]

/-- Сверка двух файлов одного требования. Каждая версия проходит свою
проверку выписки и оценки потерь на общей паре дат. -/
private def positionFromFile (f : Damages.File K P) (cut known : Surety.Moment) := do
  let receipts ← f.entries cut known
  let loss ← f.assessLoss receipts cut known
  return (loss,loss.net - Damages.sumCredits receipts .paidDamages)

private theorem position_from_witness (h : FullDamagesConsistency.History K P) (cut known : Surety.Moment)
    (valid : (FullDamagesConsistency.model K P (K × Nat)).admissible ⟨h,cut,known,()⟩)
    (w : Composition.Witness (FullDamagesConsistency.model K P (K × Nat)) ⟨h,cut,known,()⟩ pos) :
    positionFromFile h.file cut known = .ok pos := by
  have receipts := (FullDamagesConsistency.file_evidence _ valid).2
  change h.file.entries cut known = .ok h.entries at receipts
  have val := w.2 () Prod.mk (.valuation _) rfl
  change h.file.assessLoss h.entries cut known = .ok pos.1 at val
  have balance := FullDamagesConsistency.witness_balance _ Prod.mk w
  simp [positionFromFile,receipts,val,← balance,bind,Except.bind,pure,Except.pure]

def compareDelayFiles (l r : Damages.File K P) (cut known : Surety.Moment) : Except (Damages.Issue K) Bool := do
  let x ← positionFromFile l cut known
  let y ← positionFromFile r cut known
  return l.ref == r.ref && x.1.actual == y.1.actual && x.1.profit == y.1.profit &&
    x.1.restored == y.1.restored && x.1.furtherReduction404 == y.1.furtherReduction404 &&
    x.2 == y.2 && (y.2 == 0 || l.market.currency == r.market.currency)

private theorem compare_positions (l r : Damages.File K P) (cut known : Surety.Moment)
    (left : positionFromFile l cut known = .ok x) (right : positionFromFile r cut known = .ok y) :
    compareDelayFiles l r cut known = .ok true ↔ l.ref = r.ref ∧ x = y ∧
      (y.2 = 0 ∨ l.market.currency = r.market.currency) := by
  obtain ⟨⟨a,b,c,d⟩,e⟩ := x
  obtain ⟨⟨f,g,h,i⟩,j⟩ := y
  simp [compareDelayFiles,left,right,bind,Except.bind,pure,Except.pure,and_assoc]

/-- Валюта оставшейся денежной обязанности существенна при положительном
остатке. Значение хранит также состав потерь до вычета выплат. -/
private def delayValue (currency : K) (pos : Damages.Loss × Nat) :=
  (pos,if pos.2 = 0 then none else some currency)

private theorem delay_value_eq (c d : K) (x y : Damages.Loss × Nat) :
    delayValue c x = delayValue d y ↔ x = y ∧ (y.2 = 0 ∨ c = d) := by
  constructor
  · intro eq
    have same : x = y := congrArg Prod.fst eq
    subst x
    by_cases zero : y.2 = 0 <;> simp_all [delayValue]
  · rintro ⟨rfl,zero | rfl⟩
    · simp [delayValue,zero]
    · rfl

/-- На общей дате все версии каждого требования должны допускать одно
значение по его полному идентификатору, даже если его нет во внешнем реестре. -/
theorem shared_delay_positions (files : I → FullDamagesConsistency.History K P)
    (cut known : Surety.Moment)
    (valid : ∀ i, (FullDamagesConsistency.model K P (K × Nat)).admissible ⟨files i,cut,known,()⟩) :
    (∃ ledger : Damages.Ref K P → Option ((Damages.Loss × Nat) × Option K),
      (∀ ref, ledger ref = none ↔ ¬ ∃ i, (files i).file.ref = ref) ∧
      ∀ i, ∃ pos, Composition.Witness (FullDamagesConsistency.model K P (K × Nat))
        ⟨files i,cut,known,()⟩ pos ∧
        ledger (files i).file.ref = some (delayValue (files i).file.market.currency pos)) ↔
      ∀ i j, (files i).file.ref = (files j).file.ref →
        compareDelayFiles (files i).file (files j).file cut known = .ok true := by
  constructor
  · rintro ⟨ledger,_,all⟩ i j same
    obtain ⟨x,wx,hx⟩ := all i
    obtain ⟨y,wy,hy⟩ := all j
    rw [same] at hx
    have left := position_from_witness (files i) cut known (valid i) wx
    have right := position_from_witness (files j) cut known (valid j) wy
    apply (compare_positions (files i).file (files j).file cut known left right).mpr
    exact ⟨same,(delay_value_eq _ _ x y).mp (Option.some.inj (hx.symm.trans hy))⟩
  · intro checks
    have existsPos (i : I) := FullDamagesConsistency.damages_realizable (A := K × Nat)
      ⟨files i,cut,known,()⟩ (valid i)
    let pos := fun i => (existsPos i).choose
    let value := fun i => delayValue (files i).file.market.currency (pos i)
    letI (ref : Damages.Ref K P) : Decidable (∃ i, (files i).file.ref = ref) := Classical.propDecidable _
    let ledger := fun ref => if h : ∃ i, (files i).file.ref = ref then some (value h.choose) else none
    refine ⟨ledger,?_,?_⟩
    · intro ref
      by_cases h : ∃ i, (files i).file.ref = ref <;> simp [ledger,h]
    · intro i
      have present : ∃ j, (files j).file.ref = (files i).file.ref := ⟨i,rfl⟩
      have read (k : I) := position_from_witness (files k) cut known (valid k) (existsPos k).choose_spec
      have agree := (compare_positions (files present.choose).file (files i).file cut known (read present.choose) (read i)).mp
        (checks present.choose i present.choose_spec)
      exact ⟨pos i,(existsPos i).choose_spec,by
        simp only [ledger,dif_pos present,Option.some.injEq]
        exact (delay_value_eq ..).mpr agree.2⟩

private theorem joined_loss_valid (cases : J → DeliveryLossHistory K P A)
    (book : DelayLossRegister I K P A) (cut known : Surety.Moment)
    (admitted : ∀ j, (deliveryLossModel K P A).admissible ⟨cases j,cut,known,()⟩)
    (scope : (delayLossFamily I K P A).admissible ⟨book,cut,known,()⟩) (i : Sum J I) :
    let histories : Sum J I → FullDamagesConsistency.History K P := fun | .inl j => (cases j).loss | .inr k => book.history k
    (FullDamagesConsistency.model K P (K × Nat)).admissible ⟨histories i,cut,known,()⟩ := by
  intro histories
  cases i with
  | inl j => exact (admitted j).2
  | inr k =>
    obtain ⟨_,_,e,eq⟩ := scope.2.2 k
    change (FullDamagesConsistency.model K P (K × Nat)).admissible ⟨book.history k,cut,known,()⟩
    change e.history = book.history k at eq
    rw [← eq]
    exact e.valid

/-- Общая денежная ведомость для нескольких дел о передаче и нескольких
записей реестра. Даты оценки и осведомлённости общие для всех версий. -/
private theorem ledger_supports_delivery_register (cases : J → DeliveryLossHistory K P A)
    (judgments : J → K) (book : DelayLossRegister I K P A) (cut known : Surety.Moment)
    (admitted : ∀ j, (deliveryLossModel K P A).admissible ⟨cases j,cut,known,()⟩)
    (ledger : Damages.Ref K P → Option ((Damages.Loss × Nat) × Option K))
    (scope : (delayLossFamily I K P A).admissible ⟨book,cut,known,()⟩) :
    let histories : Sum J I → FullDamagesConsistency.History K P := fun | .inl j => (cases j).loss | .inr i => book.history i
    ((∀ ref, ledger ref = none ↔ ¬ ∃ i, (histories i).file.ref = ref) ∧
      ∀ i, ∃ pos, Composition.Witness (FullDamagesConsistency.model K P (K × Nat))
        ⟨histories i,cut,known,()⟩ pos ∧
        ledger (histories i).file.ref = some (delayValue (histories i).file.market.currency pos)) ↔
        (∀ ref, ledger ref = none ↔ ¬ ∃ i, (histories i).file.ref = ref) ∧
        (∃ awards, Composition.Witness (delayLossFamily I K P A) ⟨book,cut,known,()⟩ awards ∧
          ∀ i, let f := (book.history i).file
            ledger f.ref = some (delayValue f.market.currency (awardPosition (awards i)))) ∧
        ∀ j, ∃ result, Composition.Witness (settledDeliveryModel K P A (judgments j))
          ⟨cases j,cut,known,()⟩ result ∧
          let f := (cases j).loss.file
          ledger f.ref = some (delayValue f.market.currency result.1.2) := by
  intro histories
  have valid := joined_loss_valid cases book cut known admitted scope
  constructor
  · rintro ⟨absent,all⟩
    have lookup (i) (pos) (w : Composition.Witness (FullDamagesConsistency.model K P (K × Nat))
        ⟨histories i,cut,known,()⟩ pos) :
        ledger (histories i).file.ref = some (delayValue (histories i).file.market.currency pos) := by
      obtain ⟨other,wo,found⟩ := all i
      have eq := Except.ok.inj ((position_from_witness _ _ _ (valid i) wo).symm.trans
        (position_from_witness _ _ _ (valid i) w))
      exact eq ▸ found
    obtain ⟨awards,rows⟩ := delay_family_realizable _ scope
    refine ⟨absent,⟨awards,rows,fun i => lookup (.inr i) _ (((Family.witness_iff ..).mp rows).2 i trivial)⟩,?_⟩
    intro j
    obtain ⟨result,paid⟩ := settled_delivery_realizable (judgments j) _ ((settled_domain ..).mpr (admitted j))
    obtain ⟨base,_,_⟩ := (Composition.witness_iff ..).mp paid
    exact ⟨result,paid,lookup (.inl j) _ ((Composition.witness_iff ..).mp base).2.1⟩
  · rintro ⟨absent,⟨awards,rows,indexed⟩,settled⟩
    refine ⟨absent,?_⟩
    intro i
    cases i with
    | inl j =>
      obtain ⟨result,paid,found⟩ := settled j
      obtain ⟨base,_,_⟩ := (Composition.witness_iff ..).mp paid
      exact ⟨_,((Composition.witness_iff ..).mp base).2.1,found⟩
    | inr i => exact ⟨_,((Family.witness_iff ..).mp rows).2 i trivial,indexed i⟩

/-- Общая денежная ведомость для нескольких дел о передаче и нескольких
записей реестра. Даты оценки и осведомлённости общие для всех версий. -/
theorem delivery_files_and_register (cases : J → DeliveryLossHistory K P A)
    (judgments : J → K) (book : DelayLossRegister I K P A) (cut known : Surety.Moment)
    (admitted : ∀ j, (deliveryLossModel K P A).admissible ⟨cases j,cut,known,()⟩)
    (scope : (delayLossFamily I K P A).admissible ⟨book,cut,known,()⟩) :
    let histories : Sum J I → FullDamagesConsistency.History K P := fun | .inl j => (cases j).loss | .inr i => book.history i
    (∀ i j, (histories i).file.ref = (histories j).file.ref →
      compareDelayFiles (histories i).file (histories j).file cut known = .ok true) ↔
      ∃ ledger : Damages.Ref K P → Option ((Damages.Loss × Nat) × Option K),
        (∀ ref, ledger ref = none ↔ ¬ ∃ i, (histories i).file.ref = ref) ∧
        (∃ awards, Composition.Witness (delayLossFamily I K P A) ⟨book,cut,known,()⟩ awards ∧
          ∀ i, let f := (book.history i).file
            ledger f.ref = some (delayValue f.market.currency (awardPosition (awards i)))) ∧
        ∀ j, ∃ result, Composition.Witness (settledDeliveryModel K P A (judgments j))
          ⟨cases j,cut,known,()⟩ result ∧
          let f := (cases j).loss.file
          ledger f.ref = some (delayValue f.market.currency result.1.2) := by
  intro histories
  rw [← shared_delay_positions histories cut known (joined_loss_valid cases book cut known admitted scope)]
  exact exists_congr fun ledger => ledger_supports_delivery_register cases judgments book cut known admitted ledger scope

/-- Для конечного перечня проверяем также пары дел, которых нет в реестре.
Индексы в результате указывают, какие документы требуют сверки. -/
def delayFileDisagreements (files : I → Damages.File K P) (indices : List I) (cut known : Surety.Moment) :=
  indices.bind fun i => indices.filterMap fun j =>
    if (files i).ref = (files j).ref then
      match compareDelayFiles (files i) (files j) cut known with
      | .ok true => none
      | .ok false => some (i,j,none)
      | .error issue => some (i,j,some issue)
    else none

theorem delay_disagreements_clear (files : I → Damages.File K P) (indices : List I)
    (cut known : Surety.Moment) :
    delayFileDisagreements files indices cut known = [] ↔
      ∀ i ∈ indices, ∀ j ∈ indices, (files i).ref = (files j).ref →
        compareDelayFiles (files i) (files j) cut known = .ok true := by
  let discrepancy := fun i j =>
    if (files i).ref = (files j).ref then
      match compareDelayFiles (files i) (files j) cut known with
      | .ok true => none
      | .ok false => some (i,j,none)
      | .error issue => some (i,j,some issue)
    else none
  have empty (i) (js : List I) : js.filterMap (discrepancy i) = [] ↔
      ∀ j ∈ js, (files i).ref = (files j).ref → compareDelayFiles (files i) (files j) cut known = .ok true := by
    induction js with
    | nil => simp [List.filterMap]
    | cons j js ih =>
      rw [List.forall_mem_cons,← ih]
      by_cases ref : (files i).ref = (files j).ref
      · cases read : compareDelayFiles (files i) (files j) cut known with
        | error e => simp [List.filterMap,discrepancy,ref,read]
        | ok b => cases b <;> simp [List.filterMap,discrepancy,ref,read]
      · simp [List.filterMap,discrepancy,ref]
  change indices.bind (fun i => indices.filterMap (discrepancy i)) = [] ↔ _
  let xs := indices
  have collect (is : List I) : is.bind (fun i => xs.filterMap (discrepancy i)) = [] ↔
      ∀ i ∈ is, ∀ j ∈ xs, (files i).ref = (files j).ref → compareDelayFiles (files i) (files j) cut known = .ok true := by
    induction is with
    | nil => simp
    | cons i is ih =>
      change xs.filterMap (discrepancy i) ++ is.bind (fun k => xs.filterMap (discrepancy k)) = [] ↔ _
      rw [List.append_eq_nil,List.forall_mem_cons,empty,ih]
  exact collect xs

private def readDelayLedger (files : I → Damages.File K P) (cut known : Surety.Moment)
    (ref : Damages.Ref K P) : List I → Option ((Damages.Loss × Nat) × Option K)
  | [] => none
  | i :: rest =>
    let f := files i
    if f.ref = ref then (positionFromFile f cut known).toOption.map (delayValue f.market.currency)
    else readDelayLedger files cut known ref rest

/-- Ведомость доступна после проверки всех версий. При расхождениях
возвращаются индексы документов и ошибки чтения. -/
def buildDelayLedger (files : I → Damages.File K P) (indices : List I) (cut known : Surety.Moment) :
    Except (List (I × I × Option (Damages.Issue K)))
      (Damages.Ref K P → Option ((Damages.Loss × Nat) × Option K)) :=
  match delayFileDisagreements files indices cut known with
  | [] => .ok (fun ref => readDelayLedger files cut known ref indices)
  | problems => .error problems

def modelsDelayLedger (files : I → FullDamagesConsistency.History K P) (indices : List I)
    (cut known : Surety.Moment) (ledger : Damages.Ref K P → Option ((Damages.Loss × Nat) × Option K)) :=
  (∀ ref, ledger ref = none ↔ ¬ ∃ i ∈ indices, (files i).file.ref = ref) ∧
  ∀ i ∈ indices, ∃ pos, Composition.Witness (FullDamagesConsistency.model K P (K × Nat))
    ⟨files i,cut,known,()⟩ pos ∧ ledger (files i).file.ref = some (delayValue (files i).file.market.currency pos)

theorem build_delay_ledger_exact (files : I → FullDamagesConsistency.History K P) (indices : List I)
    (cut known : Surety.Moment)
    (valid : ∀ i ∈ indices, (FullDamagesConsistency.model K P (K × Nat)).admissible ⟨files i,cut,known,()⟩)
    (ledger : Damages.Ref K P → Option ((Damages.Loss × Nat) × Option K)) :
    buildDelayLedger (fun i => (files i).file) indices cut known = .ok ledger ↔
      modelsDelayLedger files indices cut known ledger := by
  let f := fun i => (files i).file
  let actual := fun ref => readDelayLedger f cut known ref indices
  have found (ref) (i) (hi : i ∈ indices) (same : (f i).ref = ref) (v)
      (agrees : ∀ j ∈ indices, (f j).ref = ref →
        ((positionFromFile (f j) cut known).toOption.map (delayValue (f j).market.currency)) = some v) :
      actual ref = some v := by
    have scan (xs : List I) (sub : ∀ j ∈ xs, j ∈ indices) (mem : i ∈ xs) :
        readDelayLedger f cut known ref xs = some v := by
      induction xs with
      | nil => cases mem
      | cons x xs ih =>
        by_cases hit : (f x).ref = ref
        · simpa only [readDelayLedger,if_pos hit] using agrees x (sub x (.head _)) hit
        · simp only [readDelayLedger,if_neg hit]
          apply ih (fun j hj => sub j (.tail _ hj))
          exact (List.mem_cons.mp mem).resolve_left (fun eq => hit (eq ▸ same))
    exact scan indices (fun _ m => m) hi
  have missing (xs : List I) (ref) (absent : ¬ ∃ i ∈ xs, (f i).ref = ref) :
      readDelayLedger f cut known ref xs = none := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have skip : (f x).ref ≠ ref := fun h => absent ⟨x,.head _,h⟩
      simp only [readDelayLedger,if_neg skip]
      exact ih (fun ⟨i,m,h⟩ => absent ⟨i,.tail _ m,h⟩)
  constructor
  · intro built
    change buildDelayLedger f indices cut known = _ at built
    cases checked : delayFileDisagreements f indices cut known with
    | cons => simp [buildDelayLedger,checked] at built
    | nil =>
      simp [buildDelayLedger,checked] at built
      subst ledger
      have all := (delay_disagreements_clear f indices cut known).mp checked
      have row (i) (hi : i ∈ indices) := FullDamagesConsistency.damages_realizable (A := K × Nat)
        ⟨files i,cut,known,()⟩ (valid i hi)
      have each (i) (hi : i ∈ indices) : ∃ pos, Composition.Witness (FullDamagesConsistency.model K P (K × Nat))
          ⟨files i,cut,known,()⟩ pos ∧ actual (f i).ref = some (delayValue (f i).market.currency pos) := by
        obtain ⟨pos,w⟩ := row i hi
        refine ⟨pos,w,found _ i hi rfl _ ?_⟩
        intro j hj same
        obtain ⟨p,v⟩ := row j hj
        have left := position_from_witness (files j) cut known (valid j hj) v
        have right := position_from_witness (files i) cut known (valid i hi) w
        have eq := (compare_positions (f j) (f i) cut known left right).mp (all j hj i hi same)
        change positionFromFile (f j) cut known = .ok p at left
        simp only [left,Except.toOption,Option.map,Option.some.injEq]
        exact (delay_value_eq ..).mpr eq.2
      refine ⟨fun ref => ⟨?_,missing indices ref⟩,each⟩
      rintro empty ⟨i,hi,rfl⟩
      obtain ⟨_,_,h⟩ := each i hi
      exact Option.noConfusion (empty.symm.trans h)
  · rintro ⟨absent,each⟩
    have checks := (delay_disagreements_clear f indices cut known).mpr (by
      intro i hi j hj same
      obtain ⟨p,w,h⟩ := each i hi
      obtain ⟨q,v,k⟩ := each j hj
      change (files i).file.ref = (files j).file.ref at same
      rw [same] at h
      exact (compare_positions (f i) (f j) cut known
        (position_from_witness (files i) cut known (valid i hi) w)
        (position_from_witness (files j) cut known (valid j hj) v)).mpr
        ⟨same,(delay_value_eq _ _ p q).mp (Option.some.inj (h.symm.trans k))⟩)
    change buildDelayLedger f indices cut known = _
    simp only [buildDelayLedger,checks,Except.ok.injEq]
    funext ref
    by_cases present : ∃ i ∈ indices, (f i).ref = ref
    · obtain ⟨i,hi,same⟩ := present
      obtain ⟨p,_,h⟩ := each i hi
      change ledger (f i).ref = _ at h
      rw [same] at h
      rw [h]
      apply found ref i hi same
      intro j hj matching
      obtain ⟨q,v,k⟩ := each j hj
      change ledger (f j).ref = _ at k
      rw [matching,h] at k
      have read := position_from_witness (files j) cut known (valid j hj) v
      change positionFromFile (f j) cut known = _ at read
      simpa only [read,Except.toOption,Option.map] using k.symm
    · exact (missing indices ref present).trans ((absent ref).mpr present).symm

/-- Перестановка и повторное включение версии сохраняют всю успешно
построенную ведомость, в том числе ответы по отсутствующим требованиям. -/
theorem delay_ledger_same_versions (files : I → FullDamagesConsistency.History K P)
    (xs ys : List I) (same : ∀ i, i ∈ xs ↔ i ∈ ys) (cut known : Surety.Moment)
    (valid : ∀ i ∈ xs, (FullDamagesConsistency.model K P (K × Nat)).admissible ⟨files i,cut,known,()⟩)
    (built : buildDelayLedger (fun i => (files i).file) xs cut known = .ok ledger) :
    buildDelayLedger (fun i => (files i).file) ys cut known = .ok ledger := by
  obtain ⟨absent,rows⟩ := (build_delay_ledger_exact files xs cut known valid ledger).mp built
  apply (build_delay_ledger_exact files ys cut known (fun i hi => valid i ((same i).mpr hi)) ledger).mpr
  exact ⟨fun ref => by simpa only [← same] using absent ref,fun i hi => rows i ((same i).mpr hi)⟩

theorem build_delivery_register_exact (cases : J → DeliveryLossHistory K P A)
    (judgments : J → K) (book : DelayLossRegister I K P A) (cut known : Surety.Moment)
    (indices : List (Sum J I)) (covers : ∀ i, i ∈ indices)
    (ledger : Damages.Ref K P → Option ((Damages.Loss × Nat) × Option K))
    (admitted : ∀ j, (deliveryLossModel K P A).admissible ⟨cases j,cut,known,()⟩)
    (scope : (delayLossFamily I K P A).admissible ⟨book,cut,known,()⟩) :
    let histories : Sum J I → FullDamagesConsistency.History K P := fun | .inl j => (cases j).loss | .inr i => book.history i
    buildDelayLedger (fun i => (histories i).file) indices cut known = .ok ledger ↔
        (∀ ref, ledger ref = none ↔ ¬ ∃ i, (histories i).file.ref = ref) ∧
        (∃ awards, Composition.Witness (delayLossFamily I K P A) ⟨book,cut,known,()⟩ awards ∧
          ∀ i, let f := (book.history i).file
            ledger f.ref = some (delayValue f.market.currency (awardPosition (awards i)))) ∧
        ∀ j, ∃ result, Composition.Witness (settledDeliveryModel K P A (judgments j))
          ⟨cases j,cut,known,()⟩ result ∧
          let f := (cases j).loss.file
          ledger f.ref = some (delayValue f.market.currency result.1.2) := by
  intro histories
  rw [build_delay_ledger_exact histories indices cut known (fun i _ => joined_loss_valid cases book cut known admitted scope i)]
  simpa only [modelsDelayLedger,covers,true_and,true_implies] using
    ledger_supports_delivery_register cases judgments book cut known admitted ledger scope

abbrev CourtAccount (K P : Type) := Except (CourtPayment.Issue K) (CourtPayment.Balance P K)

def courtEntry (h : DeliveryLossHistory K P A) (judgment : K) (cut known : Surety.Moment) : CourtAccount K P :=
  CourtPayment.settle h.delivery.record h.delivery.schedule.ref judgment h.loss.file.market.currency
    h.loss.file cut known

private theorem court_entry_of_witness (h : DeliveryLossHistory K P A) (judgment : K) (cut known : Surety.Moment)
    (w : Composition.Witness (settledDeliveryModel K P A judgment) ⟨h,cut,known,()⟩ result) :
    result.2 = courtEntry h judgment cut known :=
  ((Composition.witness_iff ..).mp w).2.1.2 () () _ rfl

theorem court_entry_gap (a : Assessment (DeliveryLossHistory K P A) Unit) (judgment : K)
    (valid : (deliveryLossModel K P A).admissible a) :
    (settledDeliveryModel K P A judgment).gap a (.inr ()) ↔
      courtEntry a.history judgment a.cut a.knownThrough = .error (.exceedsAccrued a.cut) := by
  obtain ⟨result,w⟩ := settled_delivery_realizable judgment a ((settled_domain ..).mpr valid)
  have read := court_entry_of_witness a.history judgment a.cut a.knownThrough w
  have status := ((Composition.witness_iff ..).mp w).2.1.1
  change CourtPayment.supportedCredits a.history.delivery.record a.history.loss.entries judgment a.cut = false ↔ _
  rw [← read]
  cases result with
  | mk main payment =>
    cases payment with
    | error e => exact ⟨fun _ => congrArg Except.error status.2,fun _ => status.1⟩
    | ok b =>
      have supported : CourtPayment.supportedCredits a.history.delivery.record a.history.loss.entries judgment a.cut = true := status.1
      simp [supported]

theorem court_gap_evidence (a : Assessment (DeliveryLossHistory K P A) Unit) (judgment : K) :
    (settledDeliveryModel K P A judgment).gap a (.inr ()) ↔
      a.history.delivery.record.accrued a.cut.day < Damages.sumCredits a.history.loss.entries (.paidCourtAward judgment) ∨
      ∃ r ∈ a.history.loss.entries, r.credit = .paidCourtAward judgment ∧
        a.history.delivery.record.accrued r.when.day < CourtPayment.paidThrough a.history.loss.entries judgment r.when :=
  CourtPayment.excess_iff ..

/-- В допустимом деле область документа и даты уже проверены. Для записи
остаются сумма на срезе и проверка платежей по датам этого акта. -/
theorem court_entry_from_rows (h : DeliveryLossHistory K P A) (judgment : K) (cut known : Surety.Moment)
    (valid : (deliveryLossModel K P A).admissible ⟨h,cut,known,()⟩) :
    let f := h.loss.file
    let paid := Damages.sumCredits h.loss.entries (.paidCourtAward judgment)
    let gross := h.delivery.record.accrued cut.day
    courtEntry h judgment cut known =
      if CourtPayment.supportedCredits h.delivery.record h.loss.entries judgment cut then
        .ok ⟨gross,paid,gross-paid,Money.paymentDuty f.ref.debtor f.ref.creditor
          (Prod.mk f.market.currency) (gross-paid)⟩
      else .error (.exceedsAccrued cut) := by
  intro f paid gross
  obtain ⟨complete,entries⟩ := FullDamagesConsistency.file_evidence (A := K × Nat)
    ⟨h.loss,cut,known,()⟩ valid.2
  obtain ⟨clock,hearing⟩ := valid.1.1
  change known.before cut = false at clock
  change h.delivery.hearing.asOf ≤ cut.day at hearing
  have refEq : (h.delivery.schedule.ref != h.loss.file.ref) = false := by simp [h.sameEpisode]
  have db : h.delivery.schedule.ref.debtor = h.delivery.hearing.obligation.duty.debtor := rfl
  have cr : h.delivery.schedule.ref.creditor = h.delivery.hearing.obligation.duty.creditor := rfl
  change h.loss.file.completeThrough.before cut = false at complete
  change h.loss.file.entries cut known = .ok h.loss.entries at entries
  cases ok : CourtPayment.supportedCredits h.delivery.record h.loss.entries judgment cut <;>
    simp [courtEntry,CourtPayment.settle,refEq,db,cr,clock,Nat.not_lt.mpr hearing,complete,
      entries,Except.mapError,bind,Except.bind,pure,Except.pure,ok,paid,gross,f,h.sameEpisode]

theorem court_entries_same_dates (l r : DeliveryLossHistory K P A) (judgment : K)
    (cut known : Surety.Moment)
    (left : (deliveryLossModel K P A).admissible ⟨l,cut,known,()⟩)
    (right : (deliveryLossModel K P A).admissible ⟨r,cut,known,()⟩)
    (file : l.loss.file = r.loss.file)
    (atCut : l.delivery.record.accrued cut.day = r.delivery.record.accrued cut.day)
    (atReceipts : ∀ row ∈ l.loss.entries, row.credit = .paidCourtAward judgment →
      l.delivery.record.accrued row.when.day = r.delivery.record.accrued row.when.day) :
    courtEntry l judgment cut known = courtEntry r judgment cut known := by
  have one := (FullDamagesConsistency.file_evidence (A := K × Nat) ⟨l.loss,cut,known,()⟩ left.2).2
  have two := (FullDamagesConsistency.file_evidence (A := K × Nat) ⟨r.loss,cut,known,()⟩ right.2).2
  change l.loss.file.entries cut known = .ok l.loss.entries at one
  change r.loss.file.entries cut known = .ok r.loss.entries at two
  rw [file] at one
  have rows := Except.ok.inj (one.symm.trans two)
  have excess : CourtPayment.supportedCredits l.delivery.record l.loss.entries judgment cut = false ↔
      CourtPayment.supportedCredits r.delivery.record l.loss.entries judgment cut = false := by
    rw [CourtPayment.excess_iff,CourtPayment.excess_iff,atCut]
    apply or_congr_right
    constructor <;> rintro ⟨row,mem,kind,bad⟩ <;> refine ⟨row,mem,kind,?_⟩
    · rwa [← atReceipts row mem kind]
    · rwa [atReceipts row mem kind]
  have support : CourtPayment.supportedCredits l.delivery.record l.loss.entries judgment cut =
      CourtPayment.supportedCredits r.delivery.record l.loss.entries judgment cut := by
    cases hl : CourtPayment.supportedCredits l.delivery.record l.loss.entries judgment cut <;>
      cases hr : CourtPayment.supportedCredits r.delivery.record l.loss.entries judgment cut <;> simp_all
  rw [court_entry_from_rows l judgment cut known left,court_entry_from_rows r judgment cut known right]
  simp only [← rows,support,atCut,file]

/-- Для денежного требования по судебному акту учитывается также идентификатор
акта. Ошибка зачёта остаётся значением в общей ведомости по актам. -/
theorem build_joint_accounts_exact (cases : J → DeliveryLossHistory K P A)
    (judgments : J → K) (book : DelayLossRegister I K P A) (cut known : Surety.Moment)
    (indices : List (Sum J I)) (covers : ∀ i, i ∈ indices)
    (ledger : Damages.Ref K P → Option ((Damages.Loss × Nat) × Option K))
    (admitted : ∀ j, (deliveryLossModel K P A).admissible ⟨cases j,cut,known,()⟩)
    (scope : (delayLossFamily I K P A).admissible ⟨book,cut,known,()⟩) :
    let histories : Sum J I → FullDamagesConsistency.History K P := fun | .inl j => (cases j).loss | .inr i => book.history i
    let key := fun j => ((cases j).loss.file.ref,judgments j)
    (buildDelayLedger (fun i => (histories i).file) indices cut known = .ok ledger ∧
      ∀ j k, key j = key k → courtEntry (cases j) (judgments j) cut known = courtEntry (cases k) (judgments k) cut known) ↔
      (∀ ref, ledger ref = none ↔ ¬ ∃ i, (histories i).file.ref = ref) ∧
      (∃ awards, Composition.Witness (delayLossFamily I K P A) ⟨book,cut,known,()⟩ awards ∧
        ∀ i, let f := (book.history i).file
          ledger f.ref = some (delayValue f.market.currency (awardPosition (awards i)))) ∧
      ∃ court : Damages.Ref K P × K → Option (CourtAccount K P),
        (∀ id, court id = none ↔ ¬ ∃ j, key j = id) ∧
        ∀ j, ∃ result, Composition.Witness (settledDeliveryModel K P A (judgments j))
          ⟨cases j,cut,known,()⟩ result ∧
          ledger (cases j).loss.file.ref = some (delayValue (cases j).loss.file.market.currency result.1.2) ∧
          court (key j) = some result.2 := by
  intro histories key
  have joint := build_delivery_register_exact cases judgments book cut known indices covers ledger admitted scope
  constructor
  · rintro ⟨built,agree⟩
    obtain ⟨absent,awards,each⟩ := joint.mp built
    letI (id : Damages.Ref K P × K) : Decidable (∃ j, key j = id) := Classical.propDecidable _
    let court := fun id => if h : ∃ j, key j = id then some (courtEntry (cases h.choose) (judgments h.choose) cut known) else none
    refine ⟨absent,awards,court,?_,?_⟩
    · intro id
      by_cases existsKey : ∃ j, key j = id <;> simp [court,existsKey]
    · intro j
      obtain ⟨result,w,listed⟩ := each j
      have present : ∃ k, key k = key j := ⟨j,rfl⟩
      refine ⟨result,w,listed,?_⟩
      simp only [court,dif_pos present,Option.some.injEq]
      exact (agree _ _ present.choose_spec).trans (court_entry_of_witness _ _ _ _ w).symm
  · rintro ⟨absent,awards,court,_,each⟩
    refine ⟨joint.mpr ⟨absent,awards,?_⟩,?_⟩
    · intro j
      obtain ⟨result,w,listed,_⟩ := each j
      exact ⟨result,w,listed⟩
    · intro j k same
      obtain ⟨x,wx,_,hx⟩ := each j
      obtain ⟨y,wy,_,hy⟩ := each k
      rw [same] at hx
      exact (court_entry_of_witness _ _ _ _ wx).symm.trans
        ((Option.some.inj (hx.symm.trans hy)).trans (court_entry_of_witness _ _ _ _ wy))

/-- При одном исходном файле на идентификатор совместимость денежных
выводов следует из допустимости дел и реестра без отдельной гипотезы
о совпадении оценок, выплат или валют. -/
theorem common_archive_builds (cases : J → DeliveryLossHistory K P A)
    (book : DelayLossRegister I K P A) (cut known : Surety.Moment)
    (indices : List (Sum J I)) (covers : ∀ i, i ∈ indices)
    (admitted : ∀ j, (deliveryLossModel K P A).admissible ⟨cases j,cut,known,()⟩)
    (scope : (delayLossFamily I K P A).admissible ⟨book,cut,known,()⟩)
    (archive : Damages.Ref K P → Damages.File K P)
    (caseSource : ∀ j, (cases j).loss.file = archive (cases j).loss.file.ref)
    (bookSource : ∀ i, (book.claim i).matter.file = archive (book.claim i).matter.file.ref) :
    let histories : Sum J I → FullDamagesConsistency.History K P := fun | .inl j => (cases j).loss | .inr i => book.history i
    ∃ ledger, buildDelayLedger (fun i => (histories i).file) indices cut known = .ok ledger ∧
      ∀ ref, ledger ref = none ↔ ¬ ∃ i, (histories i).file.ref = ref := by
  intro histories
  have source (i) : (histories i).file = archive (histories i).file.ref := by
    cases i with
    | inl j => exact caseSource j
    | inr k =>
      obtain ⟨_,_,e,eq⟩ := scope.2.2 k
      have doc : (book.history k).file = (book.claim k).matter.file := eq ▸ e.file
      change (book.history k).file = archive (book.history k).file.ref
      rw [doc,← bookSource]
  have valid := joined_loss_valid cases book cut known admitted scope
  have checks (i j) (same : (histories i).file.ref = (histories j).file.ref) :
      compareDelayFiles (histories i).file (histories j).file cut known = .ok true := by
    have doc := (source i).trans ((congrArg archive same).trans (source j).symm)
    obtain ⟨pos,w⟩ := FullDamagesConsistency.damages_realizable (A := K × Nat)
      ⟨histories j,cut,known,()⟩ (valid j)
    have read := position_from_witness (histories j) cut known (valid j) w
    rw [doc]
    exact (compare_positions _ _ _ _ read read).mpr ⟨rfl,rfl,Or.inr rfl⟩
  obtain ⟨ledger,absent,rows⟩ := (shared_delay_positions histories cut known valid).mpr checks
  refine ⟨ledger,?_,absent⟩
  apply (build_delay_ledger_exact histories indices cut known (fun i _ => valid i) ledger).mpr
  exact ⟨fun ref => by simpa only [covers,true_and] using absent ref,fun i _ => rows i⟩

/-- Общий архив убытков и совпадение начислений на значимые даты дают
одновременно обе ведомости, включая сохранённые пробелы судебного зачёта. -/
theorem common_archive_joint_accounts (cases : J → DeliveryLossHistory K P A)
    (judgments : J → K) (book : DelayLossRegister I K P A) (cut known : Surety.Moment)
    (indices : List (Sum J I)) (covers : ∀ i, i ∈ indices)
    (admitted : ∀ j, (deliveryLossModel K P A).admissible ⟨cases j,cut,known,()⟩)
    (scope : (delayLossFamily I K P A).admissible ⟨book,cut,known,()⟩)
    (archive : Damages.Ref K P → Damages.File K P)
    (caseSource : ∀ j, (cases j).loss.file = archive (cases j).loss.file.ref)
    (bookSource : ∀ i, (book.claim i).matter.file = archive (book.claim i).matter.file.ref)
    (dates : ∀ j k, (cases j).loss.file.ref = (cases k).loss.file.ref → judgments j = judgments k →
      (cases j).delivery.record.accrued cut.day = (cases k).delivery.record.accrued cut.day ∧
      ∀ row ∈ (cases j).loss.entries, row.credit = .paidCourtAward (judgments j) →
        (cases j).delivery.record.accrued row.when.day = (cases k).delivery.record.accrued row.when.day) :
    let histories : Sum J I → FullDamagesConsistency.History K P := fun | .inl j => (cases j).loss | .inr i => book.history i
    let key := fun j => ((cases j).loss.file.ref,judgments j)
    ∃ ledger, ∃ court : Damages.Ref K P × K → Option (CourtAccount K P), buildDelayLedger (fun i => (histories i).file) indices cut known = .ok ledger ∧
      (∀ ref, ledger ref = none ↔ ¬ ∃ i, (histories i).file.ref = ref) ∧
      (∀ id, court id = none ↔ ¬ ∃ j, key j = id) ∧
      (∃ awards, Composition.Witness (delayLossFamily I K P A) ⟨book,cut,known,()⟩ awards ∧
        ∀ i, let f := (book.history i).file
          ledger f.ref = some (delayValue f.market.currency (awardPosition (awards i)))) ∧
      ∀ j, ∃ result, Composition.Witness (settledDeliveryModel K P A (judgments j))
        ⟨cases j,cut,known,()⟩ result ∧
        ledger (cases j).loss.file.ref = some (delayValue (cases j).loss.file.market.currency result.1.2) ∧
        court (key j) = some result.2 := by
  intro histories key
  obtain ⟨ledger,built,absent⟩ := common_archive_builds cases book cut known indices covers
    admitted scope archive caseSource bookSource
  have agree (j k) (same : key j = key k) :
      courtEntry (cases j) (judgments j) cut known = courtEntry (cases k) (judgments k) cut known := by
    have ref := congrArg Prod.fst same
    have act := congrArg Prod.snd same
    have doc := (caseSource j).trans ((congrArg archive ref).trans (caseSource k).symm)
    obtain ⟨atCut,atReceipts⟩ := dates j k ref act
    rw [← show judgments j = judgments k from act]
    exact court_entries_same_dates _ _ _ cut known (admitted j) (admitted k) doc atCut atReceipts
  obtain ⟨_,awards,court,domain,rows⟩ := (build_joint_accounts_exact cases judgments book cut known
    indices covers ledger admitted scope).mp ⟨built,agree⟩
  exact ⟨ledger,court,built,absent,domain,awards,rows⟩

/-- Расчёт на общем срезе по одному назначению. Первая позиция — долг,
на который отнесены платежи, вторая — другой остаток. -/
def designatedAssessment (due other paid : Nat) (cut known : Surety.Moment) :
    Assessment PaymentConsistency.History Unit :=
  ⟨⟨⟨due,other⟩,paid,.only .first⟩,cut,known,()⟩

def designatedFigures (due other paid : Nat) : PaymentDischargeConsistency.Account → Nat
  | .debt .first => due - paid
  | .debt .second => other
  | .unapplied => paid - due

private theorem designated_witness (due other paid : Nat) (cut known : Surety.Moment)
    (clock : known.before cut = false) :
    Composition.Witness PaymentDischargeConsistency.combined (designatedAssessment due other paid cut known)
      (⟨min paid due,0⟩,designatedFigures due other paid) := by
  let a := designatedAssessment due other paid cut known
  have feasible : PaymentDischargeConsistency.settlement.admissible a := by
    refine ⟨clock,?_⟩
    change min paid due ≤ due + other ∧ min paid due ≤ due
    omega
  obtain ⟨⟨shares,out⟩,w,agree⟩ := PaymentDischargeConsistency.combined_covers_payment a feasible
  have allowed := w.1.1
  change PaymentAllocation.Order.Allows (.only .first) ⟨due,other⟩ (min paid due) shares at allowed
  obtain ⟨_,_,total,zero⟩ := allowed
  change shares.second = 0 at zero
  change shares.first + shares.second = min paid due at total
  have sx : shares = ⟨min paid due,0⟩ := by cases shares; simp_all
  subst shares
  have one := agree.1 .first
  have two := agree.1 .second
  have rest := agree.2
  change out (.debt .first) + min paid due = due at one
  change out (.debt .second) + 0 = other at two
  change out .unapplied + (min paid due + 0) = paid at rest
  have ox : out = designatedFigures due other paid := by
    funext k
    cases k with
    | unapplied => change _ = paid - due; omega
    | debt side => cases side <;> simp only [designatedFigures] <;> omega
  exact ox ▸ w

def offerOutcome (f : PartialOfferDischarge.File) (remaining : Nat) (cut known : Surety.Moment) : Prop :=
    let a : Assessment PartialOfferDischarge.File Unit := ⟨f,cut,known,()⟩
    (∃ status, Composition.Witness PartialOfferDischarge.model a (status,remaining) ∧
      Composition.Witness PartialOfferDischarge.byParagraph a (status,remaining)) ∧
    ((∃ status, Composition.Witness PartialOfferDischarge.model a (status,remaining) ∧
      PartialOfferDischarge.responseFits f .refusedAsIncomplete status) ↔
      f.event = .proposed ∧ PartialPerformance.MayRefuseUnder311 f.enrichment f.offer)

/-- Сверка одного предложения с журналом. Ранее зачтённые поступления
уменьшают исходный долг до предъявления этого предложения. -/
private def OfferReview (gross total remaining : Nat) (cut known : Surety.Moment) : Prop :=
  ∀ (f : PartialOfferDischarge.File) (prior : Nat),
    f.offer.due = gross - prior → total = prior + PartialOfferDischarge.received f →
    offerOutcome f remaining cut known

private theorem offer_review (gross total : Nat) (cut known : Surety.Moment)
    (clock : known.before cut = false) : OfferReview gross total (gross-total) cut known := by
  intro f prior due credited
  unfold offerOutcome
  intro a
  have rest : f.event.balance = gross-total := by
    obtain ⟨h,event⟩ := f
    cases event <;> simp [PartialOfferDischarge.received,Money.PaymentEvent.balance] at due credited ⊢ <;> omega
  obtain ⟨⟨status,n⟩,w⟩ := PartialOfferDischarge.jointly_realizable a clock
  have eq := ((PartialOfferDischarge.witness_exact a clock status n).mp w).2.trans rest
  have grouped := (PartialOfferDischarge.applications.witness_iff PartialOfferDischarge.valid
    (fun _ _ => True) a (status,n)).mpr w
  refine ⟨⟨status,eq ▸ w,eq ▸ grouped⟩,?_⟩
  rw [PartialOfferDischarge.refusal_record a clock]
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · rintro ⟨event,may⟩
    refine ⟨event,may,?_⟩
    change gross-total = f.offer.due
    rw [← rest,event]
    rfl

/-- Квитанция может находиться в любой позиции проверенной выписки.
Предложению без зачисления соответствует прежняя выписка целиком. -/
def recordsOffer (f : PartialOfferDischarge.File) (kind : Damages.Credit K)
    (prior current : List (Damages.Receipt K P)) : Prop :=
  match f.event with
  | .proposed => current = prior
  | .credited _ => ∃ before after row, prior = before ++ after ∧ current = before ++ row :: after ∧
      row.credit = kind ∧ row.amount = f.offer.offered

private theorem sum_insert_receipt (kind : Damages.Credit K) (before after : List (Damages.Receipt K P))
    (row : Damages.Receipt K P) (target : row.credit = kind) :
    Damages.sumCredits (before ++ row :: after) kind = Damages.sumCredits (before ++ after) kind + row.amount := by
  let step := fun (n : Nat) (r : Damages.Receipt K P) => if r.credit == kind then n+r.amount else n
  have shift (xs : List (Damages.Receipt K P)) (n k : Nat) :
      xs.foldl step (n+k) = xs.foldl step n + k := by
    induction xs generalizing n with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.foldl]
      have move : step (n+k) r = step n r + k := by
        dsimp only [step]
        split <;> omega
      rw [move,ih]
  change List.foldl step 0 _ = List.foldl step 0 _ + row.amount
  simp only [List.foldl_append,List.foldl]
  have add (n : Nat) : step n row = n + row.amount := by simp [step,target]
  rw [add,shift]

private theorem payment_in_total (rows : List (Damages.Receipt K P)) (judgment : K)
    (r : Damages.Receipt K P) (mem : r ∈ rows) (target : r.credit = .paidCourtAward judgment) :
    r.amount ≤ CourtPayment.paidThrough rows judgment r.when := by
  let timely := rows.filter fun v => !r.when.before v.when
  have inside : r ∈ timely := List.mem_filter.mpr ⟨mem,by simp [Surety.Moment.before]⟩
  have split (xs : List (Damages.Receipt K P)) (h : r ∈ xs) :
      ∃ l t, xs = l ++ r :: t := by
    induction xs with
    | nil => cases h
    | cons x xs ih =>
      cases h with
      | head => exact ⟨[],xs,rfl⟩
      | tail _ ht =>
        obtain ⟨l,t,rfl⟩ := ih ht
        exact ⟨x :: l,t,rfl⟩
  obtain ⟨l,t,eq⟩ := split timely inside
  change r.amount ≤ Damages.sumCredits timely _
  rw [eq,sum_insert_receipt _ _ _ _ target]
  omega

/-- Все поступления одного момента учтены. При равной отметке времени
рассматриваем выбранную квитанцию последней внутри этой группы. -/
def DatedCourtOffer (gross paid : Nat) (r : Damages.Receipt K P) : Prop :=
  ∀ facts : PartialPerformance.EnrichmentCase,
    let h : PartialPerformanceConsistency.History := ⟨facts,⟨gross - (paid-r.amount),r.amount⟩⟩
    ∃ (cap : h.offer.offered ≤ h.offer.due) (balance : Nat),
      balance + paid = gross ∧
      offerOutcome ⟨h,.credited cap⟩ balance r.when r.when

private theorem dated_offer_exact (gross paid : Nat) (r : Damages.Receipt K P)
    (counted : r.amount ≤ paid) : DatedCourtOffer gross paid r ↔ paid ≤ gross := by
  constructor
  · intro all
    obtain ⟨_,n,eq,_⟩ := all ⟨False,False,fun _ _ => False⟩
    omega
  · intro fits facts h
    have cap : h.offer.offered ≤ h.offer.due := by change r.amount ≤ gross - (paid-r.amount); omega
    let f : PartialOfferDischarge.File := ⟨h,.credited cap⟩
    have clock : r.when.before r.when = false := by simp [Surety.Moment.before]
    refine ⟨cap,gross-paid,by omega,?_⟩
    apply offer_review gross paid r.when r.when clock f (paid-r.amount) rfl
    change paid = paid-r.amount+r.amount
    omega

def DatedCredits (a : Assessment (DeliveryLossHistory K P A) Unit) (judgment : K) : Prop :=
  let rows := a.history.loss.entries
  let accrued := a.history.delivery.record.accrued
  Damages.sumCredits rows (.paidCourtAward judgment) ≤ accrued a.cut.day ∧
  ∀ r ∈ rows, r.credit = .paidCourtAward judgment →
    DatedCourtOffer (accrued r.when.day) (CourtPayment.paidThrough rows judgment r.when) r

theorem court_dated_offers_exact (a : Assessment (DeliveryLossHistory K P A) Unit) (judgment : K)
    (valid : (deliveryLossModel K P A).admissible a) :
    courtEntry a.history judgment a.cut a.knownThrough ≠ .error (.exceedsAccrued a.cut) ↔
      DatedCredits a judgment := by
  unfold DatedCredits
  let rows := a.history.loss.entries
  unfold Ne
  rw [← court_entry_gap a judgment valid,court_gap_evidence]
  constructor
  · intro ok
    refine ⟨Nat.le_of_not_lt (fun bad => ok (.inl bad)),?_⟩
    intro r mem target
    apply (dated_offer_exact _ _ _ (payment_in_total rows judgment r mem target)).mpr
    exact Nat.le_of_not_lt (fun bad => ok (.inr ⟨r,mem,target,bad⟩))
  · rintro ⟨cap,each⟩ (bad | ⟨r,mem,target,bad⟩)
    · exact (Nat.not_lt_of_ge cap) bad
    · exact (Nat.not_lt_of_ge ((dated_offer_exact _ _ _ (payment_in_total rows judgment r mem target)).mp
        (each r mem target))) bad

private def datedExample (a : Assessment (DeliveryLossHistory String String String) Unit) :=
  let rows := a.history.loss.entries
  let r := rows.get? 1
  r.map fun row => (a.history.delivery.record.accrued row.when.day,
    CourtPayment.paidThrough rows "акт 1" row.when,a.history.delivery.record.accrued a.cut.day)

example : datedExample partialCourtCase = some (4,4,10) ∧
    datedExample earlyCourtCase = some (2,4,10) := ⟨rfl,rfl⟩

def RecordedOfferReview (rows : List (Damages.Receipt K P)) (kind : Damages.Credit K)
    (gross remaining : Nat) (cut known : Surety.Moment) : Prop :=
  ∀ (f : PartialOfferDischarge.File) prior, recordsOffer f kind prior rows →
    f.offer.due = gross - Damages.sumCredits prior kind →
    offerOutcome f remaining cut known

private theorem from_recorded_offer (rows : List (Damages.Receipt K P)) (kind : Damages.Credit K)
    (proof : OfferReview gross (Damages.sumCredits rows kind) remaining cut known) :
    RecordedOfferReview rows kind gross remaining cut known := by
  intro f prior record due
  apply proof f _ due
  obtain ⟨h,event⟩ := f
  cases event with
  | proposed => change rows = prior at record; simp [record,PartialOfferDischarge.received]
  | credited cap =>
    obtain ⟨before,after,row,rfl,rfl,target,amount⟩ := record
    rw [sum_insert_receipt _ _ _ _ target,amount]
    rfl

/-- Начисления на один срез фиксированы. Выписки можно пополнять
квитанциями разных назначений, сохраняя порядок самих предложений. -/
inductive OfferSequence (gross : Damages.Credit K → Nat) :
    List (Damages.Receipt K P) → List (Damages.Credit K × PartialOfferDischarge.File) →
    List (Damages.Receipt K P) → Prop where
  | nil (rows) : OfferSequence gross rows [] rows
  | cons {prior next final kind f rest} :
    recordsOffer f kind prior next →
    (next.map Damages.Receipt.id).eraseDups.length = next.length →
    f.offer.due = gross kind - Damages.sumCredits prior kind →
    OfferSequence gross next rest final →
    OfferSequence gross prior ((kind,f) :: rest) final

def postOffer (balance : Damages.Credit K → Nat) (kind : Damages.Credit K)
    (f : PartialOfferDischarge.File) (key : Damages.Credit K) :=
  if key = kind then balance key - PartialOfferDischarge.received f else balance key

def replayOffers (balance : Damages.Credit K → Nat)
    (offers : List (Damages.Credit K × PartialOfferDischarge.File)) :=
  offers.foldl (fun b e => postOffer b e.1 e.2) balance

def offersSupported (cut known : Surety.Moment) (balance : Damages.Credit K → Nat) :
    List (Damages.Credit K × PartialOfferDischarge.File) → Prop
  | [] => True
  | (kind,f) :: rest =>
    let next := postOffer balance kind f
    offerOutcome f (next kind) cut known ∧ offersSupported cut known next rest

private theorem sum_insert_other (kind : Damages.Credit K) (before after : List (Damages.Receipt K P))
    (r : Damages.Receipt K P) (other : r.credit ≠ kind) :
    Damages.sumCredits (before ++ r :: after) kind = Damages.sumCredits (before ++ after) kind := by
  simp [Damages.sumCredits,List.foldl_append,List.foldl,other]

private theorem posted_balance (f : PartialOfferDischarge.File) (kind : Damages.Credit K)
    (prior next : List (Damages.Receipt K P)) (record : recordsOffer f kind prior next)
    (gross : Damages.Credit K → Nat) :
    postOffer (fun k => gross k - Damages.sumCredits prior k) kind f =
      fun k => gross k - Damages.sumCredits next k := by
  funext k
  obtain ⟨h,event⟩ := f
  cases event with
  | proposed =>
    change next = prior at record
    simp [postOffer,record,PartialOfferDischarge.received]
  | credited cap =>
    obtain ⟨before,after,row,rfl,rfl,target,amount⟩ := record
    by_cases same : k = kind
    · subst k
      simp [postOffer,PartialOfferDischarge.received,sum_insert_receipt _ _ _ _ target,amount,Nat.sub_sub]
    · rw [sum_insert_other _ _ _ _ (fun eq => same (eq.symm.trans target))]
      simp [postOffer,same]

theorem offer_sequence_reconciles (gross : Damages.Credit K → Nat)
    (cut known : Surety.Moment) (clock : known.before cut = false)
    {prior final : List (Damages.Receipt K P)} {offers}
    (chain : OfferSequence gross prior offers final) :
    let opening := fun k => gross k - Damages.sumCredits prior k
    offersSupported cut known opening offers ∧
      replayOffers opening offers = fun k => gross k - Damages.sumCredits final k := by
  induction chain with
  | nil => exact ⟨trivial,rfl⟩
  | @cons prior next final kind f rest record _unique due _tail ih =>
    intro opening
    have step := posted_balance f kind prior next record gross
    change postOffer opening kind f = _ at step
    obtain ⟨supported,balances⟩ := ih
    refine ⟨⟨?_,?_⟩,?_⟩
    · change offerOutcome f (postOffer opening kind f kind) cut known
      rw [step]
      exact from_recorded_offer next kind (offer_review _ _ _ _ clock) f prior record due
    · change offersSupported cut known (postOffer opening kind f) rest
      rw [step]
      exact supported
    · change replayOffers (postOffer opening kind f) rest = _
      rw [step]
      exact balances

private def damagesOffer (credited : Bool) : PartialOfferDischarge.File :=
  let h : PartialPerformanceConsistency.History :=
    ⟨⟨False,False,fun _ _ => False⟩,⟨39,9⟩⟩
  ⟨h,if credited then .credited (by decide : 9 ≤ 39) else .proposed⟩

example : let a := partialCourtCase
    let rows := a.history.loss.entries
    let prior := rows.filter fun r => r.credit != .paidDamages
    recordsOffer (damagesOffer true) .paidDamages prior rows ∧
      recordsOffer (damagesOffer false) .paidDamages prior prior ∧
      (damagesOffer true).event.balance = 30 ∧ (damagesOffer false).event.balance = 39 := by
  intro a rows prior
  refine ⟨?_,rfl,rfl,rfl⟩
  exact ⟨[],rows.drop 1,rows.get ⟨0,by decide⟩,rfl,rfl,rfl,rfl⟩

/-- В выписке две квитанции. Предложение и последующее зачисление 9
разделены в истории, хотя у них один предмет и одна сумма. -/
example :
    let rows := partialCourtCase.history.loss.entries
    let court : PartialOfferDischarge.File :=
      ⟨⟨(damagesOffer true).enrichment,⟨10,4⟩⟩,.credited (by decide)⟩
    let gross : Damages.Credit String → Nat := fun k => if k = .paidDamages then 39 else 10
    let offers := [(.paidCourtAward "акт 1",court),(.paidDamages,damagesOffer false),
      (.paidDamages,damagesOffer true)]
    OfferSequence gross [] offers rows ∧ replayOffers gross offers .paidDamages = 30 ∧
      replayOffers gross offers (.paidCourtAward "акт 1") = 6 := by
  intro rows court gross offers
  refine ⟨?_,rfl,rfl⟩
  let onlyCourt := rows.drop 1
  refine OfferSequence.cons (next := onlyCourt) ?_ ?_ ?_ ?_
  · exact ⟨[],[],rows.get ⟨1,by decide⟩,rfl,rfl,rfl,rfl⟩
  · rfl
  · rfl
  refine OfferSequence.cons (next := onlyCourt) ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  refine OfferSequence.cons (next := rows) ?_ ?_ ?_ (.nil _)
  · exact ⟨[],onlyCourt,rows.get ⟨0,by decide⟩,rfl,rfl,rfl,rfl⟩
  · rfl
  · rfl

/-- На срезе отдельно суммируются документированные платежи двух назначений.
Остаток убытков переходит во вторую сверку без повторного списания. -/
def DischargeReview (a : Assessment (DeliveryLossHistory K P A) Unit)
    (judgment lossDuty courtDuty : K)
    (result : (DeliveryOutcome A × (Damages.Loss × Nat)) × CourtAccount K P) : Prop :=
    let loss := result.1.2
    let gross := result.1.1.award
    let damagesPaid := Damages.sumCredits a.history.loss.entries .paidDamages
    let courtPaid := Damages.sumCredits a.history.loss.entries (.paidCourtAward judgment)
    let afterLoss := designatedFigures loss.1.net gross damagesPaid
    let afterCourt := designatedFigures gross loss.2 courtPaid
    Specializes PaymentConsistency.distribution (entry ⟨.performance,14⟩).statement ∧
    Specializes PaymentDischargeConsistency.settlement (entry ⟨.termination,1⟩).statement ∧
    paymentBookAgrees a judgment lossDuty courtDuty result ∧
    RecordedOfferReview a.history.loss.entries .paidDamages loss.1.net loss.2 a.cut a.knownThrough ∧
    Composition.Witness PaymentDischargeConsistency.combined
      (designatedAssessment loss.1.net gross damagesPaid a.cut a.knownThrough)
      (⟨min damagesPaid loss.1.net,0⟩,afterLoss) ∧
    afterLoss (.debt .first) = loss.2 ∧ afterLoss (.debt .second) = gross ∧
    ∀ b, result.2 = .ok b →
      RecordedOfferReview a.history.loss.entries (.paidCourtAward judgment) gross b.unpaid a.cut a.knownThrough ∧
      Composition.Witness PaymentDischargeConsistency.combined
        (designatedAssessment gross loss.2 courtPaid a.cut a.knownThrough)
        (⟨min courtPaid gross,0⟩,afterCourt) ∧
      afterCourt (.debt .first) = b.unpaid ∧ afterCourt (.debt .second) = loss.2 ∧
      afterCourt .unapplied = 0

theorem delivery_discharge_paragraphs (a : Assessment (DeliveryLossHistory K P A) Unit)
    (judgment lossDuty courtDuty : K)
    (valid : (deliveryLossModel K P A).admissible a)
    (result) (settled : Composition.Witness (settledDeliveryModel K P A judgment) a result) :
    DischargeReview a judgment lossDuty courtDuty result := by
  unfold DischargeReview
  intro loss gross damagesPaid courtPaid afterLoss afterCourt
  have clock : a.knownThrough.before a.cut = false := valid.1.1.1
  obtain ⟨other,wo,book⟩ := delivery_payment_book_by_key judgment lossDuty courtDuty a
    ((settled_domain ..).mpr valid)
  rw [settled_delivery_unique judgment a other result wo settled] at book
  obtain ⟨base,paid,_⟩ := (Composition.witness_iff ..).mp settled
  obtain ⟨_,damage,_⟩ := (Composition.witness_iff ..).mp base
  have balance := FullDamagesConsistency.witness_balance _ Prod.mk damage
  refine ⟨.direct,.direct,book,?_,designated_witness _ _ _ _ _ clock,balance.symm,rfl,?_⟩
  · apply from_recorded_offer
    change OfferReview _ _ result.1.2.2 _ _
    rw [balance]
    exact offer_review _ _ _ _ clock
  intro b ok
  have evidence := paid.1
  rw [ok] at evidence
  have credit : b.credited = courtPaid := evidence.2.2.1
  have accounted := evidence.2.2.2.1
  have observed : gross = a.history.delivery.record.accrued a.cut.day :=
    ((Composition.witness_iff ..).mp base).1.2 () () (.award .record _) rfl
  change b.unpaid + b.credited = a.history.delivery.record.accrued a.cut.day at accounted
  have net : gross - courtPaid = b.unpaid := by omega
  refine ⟨from_recorded_offer _ _ (net ▸ offer_review gross courtPaid _ _ clock),designated_witness _ _ _ _ _ clock,net,rfl,?_⟩
  · change courtPaid - gross = 0
    omega

/-- Начисления двух рассматриваемых долгов задают начальные данные.
Итог воспроизводит убытки и всякий установленный судебный остаток. -/
def DeliveryOfferSequence (a : Assessment (DeliveryLossHistory K P A) Unit) (judgment : K)
    (result : (DeliveryOutcome A × (Damages.Loss × Nat)) × CourtAccount K P) : Prop :=
  ∀ (gross : Damages.Credit K → Nat) prior offers,
    gross .paidDamages = result.1.2.1.net →
    gross (.paidCourtAward judgment) = result.1.1.award →
    OfferSequence gross prior offers a.history.loss.entries →
    let opening := fun k => gross k - Damages.sumCredits prior k
    let final := replayOffers opening offers
    offersSupported a.cut a.knownThrough opening offers ∧ final .paidDamages = result.1.2.2 ∧
      ∀ b, result.2 = .ok b → final (.paidCourtAward judgment) = b.unpaid

theorem delivery_offer_sequence (a : Assessment (DeliveryLossHistory K P A) Unit) (judgment : K)
    (valid : (deliveryLossModel K P A).admissible a)
    (result) (settled : Composition.Witness (settledDeliveryModel K P A judgment) a result) :
    DeliveryOfferSequence a judgment result := by
  intro gross prior offers losses award chain opening final
  obtain ⟨supported,eq⟩ := offer_sequence_reconciles gross a.cut a.knownThrough valid.1.1.1 chain
  have review := delivery_discharge_paragraphs a judgment judgment judgment valid result settled
  obtain ⟨_,_,_,_,_,balance,_,court⟩ := review
  refine ⟨supported,?_,?_⟩
  · change final .paidDamages = result.1.2.2
    simp only [show final = _ from eq,losses]
    exact balance
  · intro b ok
    obtain ⟨_,_,left,_,_⟩ := court b ok
    change final (.paidCourtAward judgment) = b.unpaid
    simp only [show final = _ from eq,award]
    exact left

/-- Ведомости одни для всех дел. Календарь каждого дела можно предъявить
после их построения и сверить с ними результат по четырём параграфам. -/
theorem archive_paragraph_outcomes (cases : J → DeliveryLossHistory K P A)
    (judgments : J → K) (book : DelayLossRegister I K P A) (cut known : Surety.Moment)
    (indices : List (Sum J I)) (covers : ∀ i, i ∈ indices)
    (admitted : ∀ j, (deliveryLossModel K P A).admissible ⟨cases j,cut,known,()⟩)
    (scope : (delayLossFamily I K P A).admissible ⟨book,cut,known,()⟩)
    (archive : Damages.Ref K P → Damages.File K P)
    (caseSource : ∀ j, (cases j).loss.file = archive (cases j).loss.file.ref)
    (bookSource : ∀ i, (book.claim i).matter.file = archive (book.claim i).matter.file.ref)
    (dates : ∀ j k, (cases j).loss.file.ref = (cases k).loss.file.ref → judgments j = judgments k →
      (cases j).delivery.record.accrued cut.day = (cases k).delivery.record.accrued cut.day ∧
      ∀ row ∈ (cases j).loss.entries, row.credit = .paidCourtAward (judgments j) →
        (cases j).delivery.record.accrued row.when.day = (cases k).delivery.record.accrued row.when.day) :
    ∃ ledger : Damages.Ref K P → Option ((Damages.Loss × Nat) × Option K),
    ∃ court : Damages.Ref K P × K → Option (CourtAccount K P),
    ∃ awards, Composition.Witness (delayLossFamily I K P A) ⟨book,cut,known,()⟩ awards ∧
      Composition.Witness (delayByParagraph I K P A) ⟨book,cut,known,()⟩ awards ∧
      (∀ i, let f := (book.history i).file
        ledger f.ref = some (delayValue f.market.currency (awardPosition (awards i)))) ∧
      (∀ listed, missingDelayClaims book listed = [] →
        ∀ c ∈ book.roster.claims, c.thing = book.roster.thing →
          ∃ i ∈ listed, book.claim i = c ∧
            ledger c.matter.file.ref = some (delayValue c.matter.file.market.currency (awardPosition (awards i)))) ∧
      ∀ j (due : PerformanceTerm.Term) (calendar : PerformanceTerm.Calendar)
        (limit : ChoiceTiming.Deadline .debtor) (w : PerformanceTerm.Window),
        let a : Assessment (DeliveryLossHistory K P A) Unit := ⟨cases j,cut,known,()⟩
        let h := a.history.delivery
        let day := h.hearing.asOf
        let choice : Assessment (ChoiceConsistency.Inaction A) Unit :=
          ⟨⟨h.terms,due,calendar,limit⟩,⟨day,0⟩,⟨day,0⟩,()⟩
        due.schedule calendar day = .determined w → h.due = w.last →
        h.main = .pending → day < h.tender.offeredOn →
        ∃ out payment, evaluate a (judgments j) due calendar = .ok (out,payment) ∧
          (∀ t, supports a choice out t) ∧
          ledger a.history.loss.file.ref = some (delayValue a.history.loss.file.market.currency out.loss) ∧
          court (a.history.loss.file.ref,judgments j) = some payment ∧
          (payment ≠ .error (.exceedsAccrued cut) ↔ DatedCredits a (judgments j)) ∧
          DeliveryOfferSequence a (judgments j) ((out.delivery,out.loss),payment) ∧
          (∀ lossDuty courtDuty, DischargeReview a (judgments j) lossDuty courtDuty ((out.delivery,out.loss),payment)) ∧
          ∀ p, out.delivery.demand p ↔
            (out.selected = some p ∨ (day = w.last ∧ p = h.terms.main)) ∧
            ¬ ∃ src, h.hearing.excludesCoercion src := by
  obtain ⟨ledger,court,_,_,_,⟨awards,registered,bookRows⟩,each⟩ :=
    common_archive_joint_accounts cases judgments book cut known indices covers admitted scope
      archive caseSource bookSource dates
  have grouped := ((delayApplications I K P A).witness_iff delayDomain delayPossible
    ⟨book,cut,known,()⟩ awards).mpr registered
  refine ⟨ledger,court,awards,registered,grouped,bookRows,?_,?_⟩
  · intro listed complete c mem thing
    obtain ⟨_,_,covered⟩ := delay_roster_covered book listed cut known scope complete
    obtain ⟨i,inside,rfl,_,_⟩ := covered c mem thing
    obtain ⟨_,_,e,eq⟩ := scope.2.2 i
    have file : (book.history i).file = (book.claim i).matter.file := eq ▸ e.file
    have row := bookRows i
    dsimp only at row
    rw [file] at row
    exact ⟨i,inside,rfl,row⟩
  intro j due calendar limit w a h day choice scheduled boundary pending future
  obtain ⟨out,payment,topics,settled,demand⟩ := common_outcome a (admitted j) (judgments j)
    due calendar limit w scheduled boundary pending future
  obtain ⟨result,old,lossRow,courtRow⟩ := each j
  have eq := settled_delivery_unique (judgments j) a result _ old settled
  rw [eq] at lossRow courtRow
  have dated := court_dated_offers_exact a (judgments j) (admitted j)
  have read : payment = courtEntry a.history (judgments j) a.cut a.knownThrough :=
    court_entry_of_witness _ _ _ _ settled
  rw [← read] at dated
  exact ⟨out,payment,(evaluate_exact a (admitted j) (judgments j) due calendar limit w
    scheduled boundary pending future out payment).mpr ⟨topics,settled⟩,topics,lossRow,courtRow,dated,delivery_offer_sequence a _ (admitted j) _ settled,
    fun l c => delivery_discharge_paragraphs a _ l c (admitted j) _ settled,demand⟩

theorem delay_register_files_exact (a : Assessment (DeliveryLossHistory K P A) Unit)
    (book : DelayLossRegister I K P A) (i : I) (judgment : K) (out : Outcome A)
    (valid : (deliveryLossModel K P A).admissible a)
    (scope : (delayLossFamily I K P A).admissible ⟨book,a.cut,a.knownThrough,()⟩)
    (paid : Composition.Witness (settledDeliveryModel K P A judgment) a ((out.delivery,out.loss),payment))
    (rows : Composition.Witness (delayLossFamily I K P A) ⟨book,a.cut,a.knownThrough,()⟩ awards)
    (ref : (book.claim i).matter.file.ref = a.history.loss.file.ref) :
    let f := a.history.loss.file
    compareDelayFiles (book.claim i).matter.file f a.cut a.knownThrough = .ok true ↔
      awardPosition (awards i) = out.loss ∧ (awards i).damagesDuty =
        Money.paymentDuty f.ref.debtor f.ref.creditor (Prod.mk f.market.currency) out.loss.2 := by
  intro f
  obtain ⟨base,_,_⟩ := (Composition.witness_iff ..).mp paid
  obtain ⟨_,delivery,_⟩ := (Composition.witness_iff ..).mp base
  have indexed := ((Family.witness_iff ..).mp rows).2 i trivial
  obtain ⟨_,_,e,history⟩ := scope.2.2 i
  have v := e.valid
  rw [history] at v
  have left := position_from_witness (book.history i) _ _ v indexed
  rw [← history,e.file] at left
  have right := position_from_witness a.history.loss _ _ valid.2 delivery
  rw [compare_positions _ _ _ _ left right]
  simp only [ref,true_and]
  apply and_congr_right
  intro same
  exact (delay_register_currency_exact a book i out rows ref (congrArg Prod.snd same)).symm

/-- Критерий существования единого исхода проверяет документы каждого
совпадающего требования, не выбирая заранее результаты локальных моделей. -/
theorem delivery_register_join_exact (a : Assessment (DeliveryLossHistory K P A) Unit)
    (book : DelayLossRegister I K P A) (judgment : K)
    (valid : (deliveryLossModel K P A).admissible a)
    (scope : (delayLossFamily I K P A).admissible ⟨book,a.cut,a.knownThrough,()⟩)
    (due : PerformanceTerm.Term) (calendar : PerformanceTerm.Calendar)
    (limit : ChoiceTiming.Deadline .debtor) (w : PerformanceTerm.Window)
    (scheduled : due.schedule calendar a.history.delivery.hearing.asOf = .determined w)
    (boundary : a.history.delivery.due = w.last) (pending : a.history.delivery.main = .pending)
    (future : a.history.delivery.hearing.asOf < a.history.delivery.tender.offeredOn) :
    let f := a.history.loss.file
    let h := a.history.delivery
    let choice : Assessment (ChoiceConsistency.Inaction A) Unit :=
      ⟨⟨h.terms,due,calendar,limit⟩,⟨h.hearing.asOf,0⟩,⟨h.hearing.asOf,0⟩,()⟩
    (∃ out payment awards, (∀ t, supports a choice out t) ∧
      Composition.Witness (settledDeliveryModel K P A judgment) a ((out.delivery,out.loss),payment) ∧
      Composition.Witness (delayLossFamily I K P A) ⟨book,a.cut,a.knownThrough,()⟩ awards ∧
      ∀ i, (book.claim i).matter.file.ref = f.ref → awardPosition (awards i) = out.loss ∧
        (awards i).damagesDuty = Money.paymentDuty f.ref.debtor f.ref.creditor (Prod.mk f.market.currency) out.loss.2) ↔
      ∀ i, (book.claim i).matter.file.ref = f.ref →
        compareDelayFiles (book.claim i).matter.file f a.cut a.knownThrough = .ok true := by
  intro f h choice
  constructor
  · rintro ⟨out,payment,awards,_,paid,rows,agree⟩ i ref
    exact (delay_register_files_exact a book i judgment out valid scope paid rows ref).mpr (agree i ref)
  · intro comparisons
    obtain ⟨out,payment,law,paid,_⟩ := common_outcome a valid judgment due calendar limit w scheduled boundary pending future
    obtain ⟨awards,rows⟩ := delay_family_realizable _ scope
    exact ⟨out,payment,awards,law,paid,rows,fun i ref =>
      (delay_register_files_exact a book i judgment out valid scope paid rows ref).mp (comparisons i ref)⟩

/-- Все расхождения и ошибки чтения среди записей данного требования,
в порядке переданного перечня. Индексы различают версии одного файла. -/
def delayRegisterIssues (book : DelayLossRegister I K P A) (indices : List I)
    (file : Damages.File K P) (cut known : Surety.Moment) : List (I × Option (Damages.Issue K)) :=
  indices.filterMap fun i =>
    let f := (book.claim i).matter.file
    if f.ref = file.ref then
      match compareDelayFiles f file cut known with
      | .ok true => none
      | .ok false => some (i,none)
      | .error issue => some (i,some issue)
    else none

theorem delay_register_issues_clear (book : DelayLossRegister I K P A) (indices : List I)
    (file : Damages.File K P) (cut known : Surety.Moment) :
    delayRegisterIssues book indices file cut known = [] ↔
      ∀ i ∈ indices, (book.claim i).matter.file.ref = file.ref →
        compareDelayFiles (book.claim i).matter.file file cut known = .ok true := by
  induction indices with
  | nil => simp [delayRegisterIssues,List.filterMap]
  | cons i rest ih =>
    rw [List.forall_mem_cons,← ih]
    by_cases same : (book.claim i).matter.file.ref = file.ref
    · cases result : compareDelayFiles (book.claim i).matter.file file cut known with
      | error e => simp [delayRegisterIssues,List.filterMap,same,result]
      | ok b => cases b <;> simp [delayRegisterIssues,List.filterMap,same,result]
    · simp [delayRegisterIssues,List.filterMap,same]

section
private def twoCourtDates := fun early : Bool => if early then earlyCourtCase.history else partialCourtCase.history

example :
    let a := partialCourtCase
    let read := fun early => courtEntry (twoCourtDates early) "акт 1" a.cut a.knownThrough
    compareDelayFiles (twoCourtDates false).loss.file (twoCourtDates true).loss.file a.cut a.knownThrough = .ok true ∧
      (twoCourtDates false).loss.file.ref = (twoCourtDates true).loss.file.ref ∧
      (read false).map (fun b => b.unpaid) = .ok 6 ∧ read true = .error (.exceedsAccrued a.cut) ∧
      read false ≠ read true := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro eq
  cases eq
end

section
private def caseWithReceipt (amount : Nat) :=
  let a := partialCourtCase
  let h := a.history.loss
  let records := h.file.receipts.map fun row =>
    if row.credit == .paidDamages then {row with amount} else row
  let file := {h.file with receipts := records}
  {a with history := {a.history with loss := {h with file}}}

private def reviewedReceipt (amount : Nat) :=
  let version := caseWithReceipt amount
  let h := version.history.loss
  {h with entries := (h.file.entries version.cut version.knownThrough).toOption.getD []}

/-- По отдельности обе версии допустимы. Требование единой ведомости
исключает их одновременное применение к одной и той же обязанности. -/
example :
    let versions := fun b : Bool => reviewedReceipt (if b then 10 else 9)
    let cut := partialCourtCase.cut
    let known := partialCourtCase.knownThrough
    (∀ b, (FullDamagesConsistency.model String String (String × Nat)).admissible
      ⟨versions b,cut,known,()⟩) ∧ ¬ ∃ ledger, modelsDelayLedger versions [false,true] cut known ledger := by
  intro versions cut known
  have valid (b : Bool) : (FullDamagesConsistency.model String String (String × Nat)).admissible
      ⟨versions b,cut,known,()⟩ := by
    cases b <;> exact ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨valid,?_⟩
  rintro ⟨ledger,realizes⟩
  have ok := (build_delay_ledger_exact versions [false,true] cut known (fun b _ => valid b) ledger).mpr realizes
  have failed : buildDelayLedger (fun i => (versions i).file) [false,true] cut known =
      .error [(false,true,none),(true,false,none)] := rfl
  rw [failed] at ok
  cases ok

private def balanceWithReceipt (amount : Nat) :=
  let version := caseWithReceipt amount
  (evaluate version "акт 1" (.fixed ⟨5,5,by decide⟩) {}).map (fun result =>
    (version.history.loss.file.ref,result.1.loss.1.net,result.1.loss.2))

example : let ref := partialCourtCase.history.loss.file.ref
    balanceWithReceipt 9 = .ok (ref,39,30) ∧ balanceWithReceipt 10 = .ok (ref,39,29) ∧
    balanceWithReceipt 39 = .ok (ref,39,0) ∧ balanceWithReceipt 40 = .ok (ref,39,0) :=
  ⟨rfl,rfl,rfl,rfl⟩

example :
    let file := fun n => (caseWithReceipt n).history.loss.file
    let compare := fun l r => compareDelayFiles l r partialCourtCase.cut partialCourtCase.knownThrough
    compare (file 9) (file 10) = .ok false ∧ compare (file 39) (file 40) = .ok true ∧
      compare (file 9) {file 9 with receipts := (file 9).receipts ++ (file 10).receipts} =
        .error (.conflictingEntry "возмещение") := ⟨rfl,rfl,rfl⟩

example :
    let test := fun x y => delayFileDisagreements
      (fun b : Bool => (caseWithReceipt (if b then y else x)).history.loss.file)
      [false,true] partialCourtCase.cut partialCourtCase.knownThrough
    test 9 10 = [(false,true,none),(true,false,none)] ∧ test 39 40 = [] := ⟨rfl,rfl⟩

example :
    let query := fun x y ref => (buildDelayLedger
      (fun b : Bool => (caseWithReceipt (if b then y else x)).history.loss.file)
      [false,true] partialCourtCase.cut partialCourtCase.knownThrough).map fun ledger =>
        (ledger ref).map fun row => (row.1.2,row.2)
    let ref := partialCourtCase.history.loss.file.ref
    query 9 9 ref = .ok (some (30,some "рубль")) ∧ query 39 40 ref = .ok (some (0,none)) ∧
      query 39 40 {ref with contract := "другой договор"} = .ok none ∧
      query 9 10 ref = .error [(false,true,none),(true,false,none)] := ⟨rfl,rfl,rfl,rfl⟩
end

theorem delivery_with_delay_register (a : Assessment (DeliveryLossHistory K P A) Unit)
    (book : DelayLossRegister I K P A) (judgment : K)
    (valid : (deliveryLossModel K P A).admissible a)
    (scope : (delayLossFamily I K P A).admissible ⟨book,a.cut,a.knownThrough,()⟩)
    (due : PerformanceTerm.Term) (calendar : PerformanceTerm.Calendar)
    (limit : ChoiceTiming.Deadline .debtor) (w : PerformanceTerm.Window)
    (scheduled : due.schedule calendar a.history.delivery.hearing.asOf = .determined w)
    (boundary : a.history.delivery.due = w.last) (pending : a.history.delivery.main = .pending)
    (future : a.history.delivery.hearing.asOf < a.history.delivery.tender.offeredOn) :
    ∃ out payment awards, evaluate a judgment due calendar = .ok (out,payment) ∧
      Composition.Witness (delayLossFamily I K P A) ⟨book,a.cut,a.knownThrough,()⟩ awards ∧
      ∀ i, (book.claim i).matter.file = a.history.loss.file → awardPosition (awards i) = out.loss := by
  obtain ⟨out,payment,law,paid,_⟩ := common_outcome a valid judgment due calendar limit w scheduled boundary pending future
  obtain ⟨awards,rows⟩ := delay_family_realizable _ scope
  exact ⟨out,payment,awards,(evaluate_exact a valid judgment due calendar limit w scheduled boundary pending future ..).mpr
    ⟨law,paid⟩,rows,fun i => delay_register_delivery_agree a book i judgment out valid scope paid rows⟩

/-- По обоим покупателям один и тот же денежный ответ проверяется по
реестру вещи и по зарегистрированному правилу об убытках. Замена выписки
об исках допускается произвольно, в том числе при споре об очереди. -/
theorem both_buyers_delay_losses (p : PriorityPair K P A) (cut known : Surety.Moment)
    (overlap : p.overlapping cut known)
    (evidence : ∀ c ∈ p.roster.claims, DelayLossEvidence c cut known) :
    Specializes (FullDamagesConsistency.model K P (K × Nat)) (entry ⟨.liability,0⟩).statement ∧
    ∀ c, ∀ member : c ∈ p.roster.claims, let h := (evidence c member).history
      ∃ loss award, Composition.Witness (FullDamagesConsistency.model K P (K × Nat))
        ⟨h,cut,known,()⟩ loss ∧
        (∀ rows : List (Filing K P), ({p.roster with filings := rows}).money c.matter.file.ref cut known Prod.mk =
          .ok award) ∧ award.damages = loss.2 ∧ award.damagesDuty =
          Money.paymentDuty c.matter.file.ref.debtor c.matter.file.ref.creditor
            (Prod.mk c.matter.file.market.currency) loss.2 := by
  constructor
  · exact damages_registered K P
  intro c member h
  obtain ⟨claims,_,_,thingA,thingB,debtorA,debtorB,different,_,_,_,clock,complete⟩ := overlap
  have refs : p.first.matter.file.ref ≠ p.second.matter.file.ref :=
    fun eq => different (congrArg Damages.Ref.creditor eq)
  have ab : (p.first.matter.file.ref == p.second.matter.file.ref) = false := by simpa using refs
  have ba : (p.second.matter.file.ref == p.first.matter.file.ref) = false := by simpa using Ne.symm refs
  have lookup : p.roster.claimRecords c.matter.file.ref = [c] ∧ c.matter.file.ref.debtor = p.roster.debtor := by
    rcases claims with order | order <;> rw [order] at member <;>
      simp [List.mem_cons] at member <;> rcases member with rfl | rfl <;>
      simp [Roster.claimRecords,order,thingA,thingB,ab,ba,debtorA,debtorB,List.filter]
  obtain ⟨award,w,read,duty⟩ := delay_loss_for_ref p.roster c cut known lookup.1 lookup.2 clock complete (evidence c member)
  exact ⟨awardPosition award,award,w,read,rfl,duty⟩

/-- Одна и та же версия выписки используется для решения о вещи и для
денежного расчёта каждого покупателя. -/
theorem disputed_joint_relief (p : PriorityPair K P A) (cut known possible confirmed : Surety.Moment)
    (overlap : p.overlapping cut known)
    (first : p.roster.firstFiling p.first.matter.file.ref cut known = .ok (none,some possible))
    (second : p.roster.firstFiling p.second.matter.file.ref cut known = .ok (some confirmed,none))
    (rows : Bool → List (Filing K P))
    (resolved : ∀ b, let r := {p.roster with filings := rows b}
      r.firstFiling p.first.matter.file.ref cut known = .ok ((if b then some possible else none),none) ∧
      r.firstFiling p.second.matter.file.ref cut known = .ok (some confirmed,none))
    (evidence : ∀ c ∈ p.roster.claims, DelayLossEvidence c cut known) :
    ∀ c, ∀ member : c ∈ p.roster.claims, ∃ loss, ∃ award : Damages.Award P (K × Nat),
      Composition.Witness (FullDamagesConsistency.model K P (K × Nat))
        ⟨(evidence c member).history,cut,known,()⟩ loss ∧ award.damages = loss.2 ∧
      p.roster.money c.matter.file.ref cut known Prod.mk = .ok award ∧
      (p.roster.MayObtain c p.give cut known ↔ ∀ b, let r := {p.roster with filings := rows b}
        r.MayObtain c p.give cut known ∧ r.money c.matter.file.ref cut known Prod.mk = .ok award) := by
  intro c mem
  obtain ⟨loss,award,law,money,balance,_⟩ := (both_buyers_delay_losses p cut known overlap evidence).2 c mem
  refine ⟨loss,award,law,balance,money p.roster.filings,?_⟩
  rw [disputed_obtaining_both_versions p cut known possible confirmed overlap first second rows resolved c mem]
  exact ⟨fun all b => ⟨all b,money (rows b)⟩,fun all b => (all b).1⟩

/-- При полном возмещении за полное неисполнение зарегистрированная
модель гл. 5 § 5 и реестр вещи дают совместный результат даже без
отдельного заявления о выборе убытков взамен вещи. -/
theorem compensation_releases_delivery (r : Roster K P A) (c : Claim K P A)
    (give : Right → K → Option A) (act : A) (cut known : Surety.Moment)
    (valid : (CompensatedPerformanceConsistency.model K P A).admissible ⟨c.matter,cut,known,()⟩)
    (total : c.matter.failure = .total) (noneChosen : c.damagesInstead = none)
    (pending : c.matter.performance.obligation.history = .pending)
    (action : give c.right c.thing = some act) (content : c.matter.performance.obligation.duty.content = .perform act)
    (due : c.matter.performance.obligation.dueDay ≤ cut.day) (applies : c.applicable.atTime known = some true)
    (unique : r.claimRecords c.matter.file.ref = [c]) (debtor : c.matter.file.ref.debtor = r.debtor)
    (complete : r.completeThrough.before cut = false) :
    Specializes (CompensatedPerformanceConsistency.model K P A) (entry ⟨.liability,4⟩).statement ∧
    ∃ out, Composition.Witness (CompensatedPerformanceConsistency.model K P A) ⟨c.matter,cut,known,()⟩ out ∧
      out.1 = .released .compensation ∧ (∀ q, ¬out.2 q) ∧
      r.assess c.matter.file.ref give cut known = .ok .released ∧ ¬r.MayObtain c give cut known := by
  constructor
  · repeat first | exact .direct | apply Specializes.typeArg | apply Specializes.arg
  obtain ⟨out,law⟩ := CompensatedPerformanceConsistency.performance_realizable
    (A := A) ⟨c.matter,cut,known,()⟩ valid
  have released := law.1.1
  dsimp only at released
  rw [total] at released
  change out.1 = .released .compensation at released
  have status := law.2 () (c.matter.file.ref.creditor,c.matter.file.ref.debtor,.perform act) (.status _) rfl
  change c.matter.status cut known = .ok out.1 at status
  rw [released] at status
  obtain ⟨clock,_,date,⟨_,_,db,cr⟩,started,_,_,_,_,_,settled⟩ := valid
  have duty := (settled total).1
  have obstacle := c.obstacle_of_release give act cut known action content duty.symm db.symm cr.symm started
    due pending applies noneChosen date status
  have read := r.assess_settled_obstacle c give cut known .released clock complete unique debtor obstacle (by intro eq; cases eq)
  refine ⟨out,law,released,?_,read,?_⟩
  · intro q h
    have bad := ((law.1.2 q).mp h).1
    rw [total] at bad
    cases bad
  · rintro ⟨_,⟨holder,preferred⟩,_⟩
    rw [read] at preferred
    cases preferred

/-- В деле о полном возмещении проверка прекращения и денежное присуждение
читают остатки из одного файла. Охвачены расчёт по условиям санкции и
переданное в материалы дела готовое решение о санкции. -/
theorem compensation_award_zero (m : Damages.PerformanceAfterLiability.Matter K P A)
    (cut known : Surety.Moment)
    (valid : (CompensatedPerformanceConsistency.model K P A).admissible ⟨m,cut,known,()⟩)
    (total : m.failure = .total)
    (source : m.sanction.usesFiledTerms m.lossRule (m.lossChoices.getD ⟨m.file.completeThrough,[]⟩) = false ∨
      m.file.penalty.isSome = true)
    (issued : Damages.PenaltyRecovery.award m.file m.breach m.sanction m.lossRule
      (m.lossChoices.getD ⟨m.file.completeThrough,[]⟩) cut known (fun _ n => n) = .ok award) :
    m.status cut known = .ok (.released .compensation) ∧ award.penalty = 0 ∧ award.damages = 0 := by
  have status := CompensatedPerformanceConsistency.status_result m cut known valid
  rw [total] at status
  refine ⟨status,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,settled⟩ := valid
  obtain ⟨_,_,_,_,_,_,_,_,_,_,net⟩ := settled total
  let choices := m.lossChoices.getD ⟨m.file.completeThrough,[]⟩
  have same : m.compensationBalances m.file cut known = .ok (.payable (.ok award.penalty) (.ok award.damages)) := by
    cases how : m.sanction.usesFiledTerms m.lossRule choices with
    | false =>
      have read := Damages.PenaltyRecovery.assess_of_award m.file m.breach m.sanction m.lossRule choices
        cut known (fun _ n => n) how issued
      simp [Damages.PerformanceAfterLiability.Matter.compensationBalances,← show choices = _ from rfl,how,read,Except.mapError,Id.run]
    | true =>
      change m.sanction.usesFiledTerms m.lossRule choices = false ∨ _ at source
      have filed := source.resolve_left (by rw [how]; decide)
      have read : m.file.award (some m.breach) cut known (fun _ n => n) = .ok award := by
        cases eq : m.file.award (some m.breach) cut known (fun _ n => n) <;>
          simp [Damages.PenaltyRecovery.award,← show choices = _ from rfl,how,eq,pure,Except.pure,bind,Except.bind] at issued ⊢
        exact issued
      simp [Damages.PerformanceAfterLiability.Matter.compensationBalances,← show choices = _ from rfl,
        how,filed,read,Except.map,Except.mapError,Id.run]
  rw [net] at same
  simpa only [Except.ok.injEq,Damages.PenaltyRecovery.Rights.payable.injEq] using same.symm

theorem restoration_valuation (f : Damages.File K P) (rows : List (Damages.Receipt K P))
    (cut known : Surety.Moment) :
    let keep := fun (r : Damages.Receipt K P) => r.credit matches .restored _
    f.assessLoss (rows.filter keep) cut known = f.assessLoss rows cut known := by
  intro keep
  have amount (xs : List (Damages.Receipt K P)) (id : K) :
      Damages.sumCredits (xs.filter keep) (.restored id) = Damages.sumCredits xs (.restored id) :=
    PerformanceInKind.CourtPayment.sumCredits_filter _ _ _ (by intro r _ eq; simp [keep,eq])
  have dated (t : Surety.Moment) : ((rows.filter keep).filter (fun r => !t.before r.when)) =
      (rows.filter (fun r => !t.before r.when)).filter keep := by
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      cases h : keep r <;> cases j : t.before r.when <;> simp [List.filter,h,j,ih]
  simp only [Damages.File.assessLoss,Damages.File.itemize,dated,amount]

/-- В деле без неустойки при полном возмещении убытков сверяются общая
выписка и два целевых запроса к тем же квитанциям. -/
theorem loss_only_bounded_balances (m : Damages.PerformanceAfterLiability.Matter K P A)
    (cut known : Surety.Moment) (pay : K → Nat → B)
    (noAward : m.file.penalty = none) (noTariff : m.sanction.selected m.file = .ok none)
    (filed : m.sanction.usesFiledTerms m.lossRule (m.lossChoices.getD ⟨m.file.completeThrough,[]⟩) = true)
    (period : m.file.actionable (some m.breach) cut known true = .ok true)
    (eligible : m.file.actionable (some m.breach) cut known = .ok true)
    (allRows : m.file.entries cut known = .ok rows)
    (restored : m.file.entries cut known (fun c => c matches .restored _) = .ok restorationRows)
    (paid : m.file.entries cut known (· == .paidDamages) = .ok paymentRows)
    (valued : m.file.assessLoss rows cut known = .ok loss)
    (bounded : m.file.boundedDamages loss.net cut known = .ok capped) :
    let remaining := capped - Damages.sumCredits paymentRows .paidDamages
    m.compensationBalances m.file cut known = .ok (.payable (.ok 0) (.ok remaining)) ∧
      (Damages.PenaltyRecovery.award m.file m.breach m.sanction m.lossRule
        (m.lossChoices.getD ⟨m.file.completeThrough,[]⟩) cut known pay).map (fun v => (v.penalty,v.damages)) =
        .ok (0,remaining) := by
  intro remaining
  have restoredValue : m.file.assessLoss restorationRows cut known = .ok loss := by
    rw [ReceiptHistory.selected_from_all _ _ _ _ allRows restored]
    exact (restoration_valuation m.file rows cut known).trans valued
  have paidTotal : Damages.sumCredits rows .paidDamages = Damages.sumCredits paymentRows .paidDamages := by
    rw [ReceiptHistory.selected_from_all _ _ _ _ allRows paid]
    exact (PerformanceInKind.CourtPayment.sumCredits_filter _ _ _ (by intro r _ eq; simp [eq])).symm
  have zeroCap (zero : m.file.boundedDamages 1 cut known = .ok 0) : capped = 0 := by
    by_cases nonzero : 1 ≤ loss.net
    · have eq := DamageBoundRestriction.file m.file cut known nonzero bounded
      rw [zero] at eq
      have := Except.ok.inj eq
      omega
    · have eq := DamageBoundRestriction.file m.file cut known (Nat.le_refl loss.net) bounded
      rw [bounded] at eq
      have := Except.ok.inj eq
      omega
  constructor
  · have read := Damages.PenaltyRecovery.assess_loss_only_bounded m.file m.breach m.sanction m.lossRule
      (m.lossChoices.getD ⟨m.file.completeThrough,[]⟩) cut known noAward noTariff period eligible
      restored paid restoredValue bounded zeroCap
    simp [Damages.PerformanceAfterLiability.Matter.compensationBalances,noAward,read,Id.run,Except.mapError,remaining]
  · simp [Damages.PenaltyRecovery.award,filed,Damages.File.award,noAward,eligible,allRows,valued,
      bounded,Penalty.DamagesRule.remaining,
      remaining,paidTotal,Option.elim,Option.any,pure,Except.pure,bind,Except.bind,Except.map]

theorem loss_only_balances (m : Damages.PerformanceAfterLiability.Matter K P A)
    (cut known : Surety.Moment) (pay : K → Nat → B)
    (noAward : m.file.penalty = none) (noTariff : m.sanction.selected m.file = .ok none)
    (filed : m.sanction.usesFiledTerms m.lossRule (m.lossChoices.getD ⟨m.file.completeThrough,[]⟩) = true)
    (period : m.file.actionable (some m.breach) cut known true = .ok true)
    (eligible : m.file.actionable (some m.breach) cut known = .ok true)
    (full : m.file.limit = .full) (noLimit : m.file.limitTerms = none)
    (allRows : m.file.entries cut known = .ok rows)
    (restored : m.file.entries cut known (fun c => c matches .restored _) = .ok restorationRows)
    (paid : m.file.entries cut known (· == .paidDamages) = .ok paymentRows)
    (valued : m.file.assessLoss rows cut known = .ok loss) :
    let remaining := loss.net - Damages.sumCredits paymentRows .paidDamages
    m.compensationBalances m.file cut known = .ok (.payable (.ok 0) (.ok remaining)) ∧
      (Damages.PenaltyRecovery.award m.file m.breach m.sanction m.lossRule
        (m.lossChoices.getD ⟨m.file.completeThrough,[]⟩) cut known pay).map (fun v => (v.penalty,v.damages)) =
        .ok (0,remaining) := by
  apply loss_only_bounded_balances m cut known pay noAward noTariff filed period eligible
    allRows restored paid valued
  simp [Damages.File.boundedDamages,full,noLimit,Damages.Limit.apply,pure,Except.pure,bind,Except.bind]

/-- При выполнении условий § 5 успешная сверка по делу без неустойки
исключает ненулевой остаток убытков и подтверждает его покрытие выплатами. -/
theorem compensation_covers_loss (m : Damages.PerformanceAfterLiability.Matter K P A)
    (cut known : Surety.Moment) (gross paid : Nat)
    (valid : (CompensatedPerformanceConsistency.model K P A).admissible ⟨m,cut,known,()⟩)
    (total : m.failure = .total)
    (calculated : m.compensationBalances m.file cut known = .ok (.payable (.ok 0) (.ok (gross-paid)))) :
    m.status cut known = .ok (.released .compensation) ∧ gross ≤ paid := by
  have status := CompensatedPerformanceConsistency.status_result m cut known valid
  rw [total] at status
  refine ⟨status,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,settled⟩ := valid
  obtain ⟨_,_,_,_,_,_,_,_,_,_,net⟩ := settled total
  rw [calculated] at net
  simp only [Except.ok.injEq,Damages.PenaltyRecovery.Rights.payable.injEq,true_and] at net
  omega

/-- В деле о полном возмещении без неустойки размер подлежащих
возмещению потерь устанавливает модель гл. 5 § 9 на том же файле.
После учтённых выплат этот размер проверяет модель гл. 5 § 5. -/
theorem compensation_with_cap (m : Damages.PerformanceAfterLiability.Matter K P A)
    (limits : LiabilityCapConsistency.History K P) (cut known : Surety.Moment) (pay : K → Nat → B)
    (same : limits.file = m.file)
    (capValid : (LiabilityCapConsistency.model K P).admissible ⟨limits,cut,known,()⟩)
    (valid : (CompensatedPerformanceConsistency.model K P A).admissible ⟨m,cut,known,()⟩)
    (total : m.failure = .total)
    (noAward : m.file.penalty = none) (noTariff : m.sanction.selected m.file = .ok none)
    (filed : m.sanction.usesFiledTerms m.lossRule (m.lossChoices.getD ⟨m.file.completeThrough,[]⟩) = true)
    (period : m.file.actionable (some m.breach) cut known true = .ok true)
    (eligible : m.file.actionable (some m.breach) cut known = .ok true)
    (allRows : m.file.entries cut known = .ok rows)
    (restored : m.file.entries cut known (fun c => c matches .restored _) = .ok restorationRows)
    (paid : m.file.entries cut known (· == .paidDamages) = .ok paymentRows)
    (valued : m.file.assessLoss rows cut known = .ok loss) :
    ∃ cap performance, Composition.Witness (LiabilityCapConsistency.model K P) ⟨limits,cut,known,()⟩ cap ∧
      Composition.Witness (CompensatedPerformanceConsistency.model K P A) ⟨m,cut,known,()⟩ performance ∧
      cap.2 loss.net ≤ Damages.sumCredits paymentRows .paidDamages ∧ performance.1 = .released .compensation ∧
      (Damages.PenaltyRecovery.award m.file m.breach m.sanction m.lossRule
        (m.lossChoices.getD ⟨m.file.completeThrough,[]⟩) cut known pay).map (fun v => (v.penalty,v.damages)) =
        .ok (0,0) := by
  obtain ⟨cap,cw⟩ := LiabilityCapConsistency.limit_realizable ⟨limits,cut,known,()⟩ capValid
  obtain ⟨performance,pw⟩ := CompensatedPerformanceConsistency.performance_realizable ⟨m,cut,known,()⟩ valid
  have bound := cw.2 () loss.net (.award _) rfl
  change limits.file.boundedDamages loss.net cut known = .ok (cap.2 loss.net) at bound
  rw [same] at bound
  obtain ⟨balances,issued⟩ := loss_only_bounded_balances m cut known pay noAward noTariff filed period eligible
    allRows restored paid valued bound
  obtain ⟨status,covered⟩ := compensation_covers_loss m cut known _ _ valid total balances
  have computed := pw.2 () (m.file.ref.creditor,m.file.ref.debtor,m.performance.obligation.duty.content) (.status _) rfl
  exact ⟨cap,performance,cw,pw,covered,Except.ok.inj (computed.symm.trans status),
    by simpa only [Nat.sub_eq_zero_of_le covered] using issued⟩

/-- Критерий применимости модели полного возмещения при наличии
проверенного положительного зачисления. Обе денежные проверки выводятся
из оценок потерь и предела до и после учёта квитанций. -/
theorem compensation_domain_from_receipts (m : Damages.PerformanceAfterLiability.Matter K P A)
    (cut known : Surety.Moment)
    (clock : known.before cut = false) (complete : m.file.completeThrough.before cut = false)
    (day : m.performance.asOf = cut.day)
    (identity : m.file.ref = m.breach.ref ∧ m.contract = m.file.ref.contract ∧
      m.file.ref.debtor = m.performance.obligation.duty.debtor ∧ m.file.ref.creditor = m.performance.obligation.duty.creditor)
    (started : cut.before m.file.ref.occurred = false) (ending : m.ending = none)
    (refusal : m.refusal = none) (substitute : m.substitute = none) (special : m.special = none)
    (understood : m.understood.atTime known = some true) (total : m.failure = .total)
    (duty : m.file.ref.duty = m.principalDuty) (cover : m.coversPerformance = .decided true known)
    (fromDate : m.coverageFrom = some cut)
    (unique : ∀ p ∈ m.file.receipts, ∀ q ∈ m.file.receipts, q.ref = p.ref → q.id = p.id → q = p)
    (noAward : m.file.penalty = none) (noTariff : m.sanction.selected m.file = .ok none)
    (filed : m.sanction.usesFiledTerms m.lossRule (m.lossChoices.getD ⟨m.file.completeThrough,[]⟩) = true)
    (period : m.file.actionable (some m.breach) cut known true = .ok true)
    (eligible : m.file.actionable (some m.breach) cut known = .ok true)
    (allRows : m.file.entries cut known = .ok rows)
    (original : m.file.assessLoss [] cut known = .ok originalLoss)
    (originalBound : m.file.boundedDamages originalLoss.net cut known = .ok opening)
    (valued : m.file.assessLoss rows cut known = .ok loss)
    (bounded : m.file.boundedDamages loss.net cut known = .ok capped) :
    let creditRows := rows.filter fun r => Damages.PerformanceAfterLiability.compensationCredit r.credit
    let paymentRows := rows.filter fun r => r.credit == .paidDamages
    ((CompensatedPerformanceConsistency.model K P A).admissible ⟨m,cut,known,()⟩ ∧
      m.status cut known = .ok (.released .compensation)) ↔
      0 < opening ∧ creditRows.any (·.amount > 0) = true ∧ capped ≤ Damages.sumCredits paymentRows .paidDamages := by
  intro creditRows paymentRows
  have credits := ReceiptHistory.select_checked m.file cut known Damages.PerformanceAfterLiability.compensationCredit allRows
  have restored := ReceiptHistory.select_checked m.file cut known (fun c => c matches .restored _) allRows
  have paid := ReceiptHistory.select_checked m.file cut known (· == .paidDamages) allRows
  let before := {m with file := {m.file with receipts := []}}
  have gross : m.compensationBalances before.file cut known = .ok (.payable (.ok 0) (.ok opening)) :=
    (loss_only_bounded_balances before cut known (fun _ n => n) noAward noTariff filed period eligible
      (rows := []) (restorationRows := []) (paymentRows := []) rfl rfl rfl original originalBound).1
  have net := (loss_only_bounded_balances m cut known (fun _ n => n) noAward noTariff filed period eligible
    allRows restored paid valued bounded).1
  dsimp only [paymentRows]
  constructor
  · rintro ⟨⟨_,_,_,_,_,_,_,_,_,_,settled⟩,_⟩
    obtain ⟨_,_,_,⟨actual,read,positive⟩,_,_,fine,damages,pos,start,final⟩ := settled total
    rw [credits] at read
    cases read
    rw [gross] at start
    rw [net] at final
    simp only [Except.ok.injEq,Damages.PenaltyRecovery.Rights.payable.injEq] at start final
    exact ⟨by omega,positive,by omega⟩
  · rintro ⟨pos,positive,enough⟩
    obtain ⟨r,mem,amount⟩ := List.any_eq_true.mp positive
    obtain ⟨raw,ref,date,kind⟩ := (ReceiptHistory.mem_entries m.file cut known _ credits r).mp mem
    have observed : m.file.receipts.any (fun r => r.ref == m.file.ref && !cut.before r.when &&
        r.amount > 0 && Damages.PerformanceAfterLiability.compensationCredit r.credit) = true := by
      exact List.any_eq_true.mpr ⟨r,raw,by simp [ref,date,amount,kind]⟩
    have valid : (CompensatedPerformanceConsistency.model K P A).admissible ⟨m,cut,known,()⟩ :=
      ⟨clock,complete,day,identity,started,ending,refusal,substitute,special,understood,fun _ =>
      ⟨duty,cover,fromDate,⟨creditRows,credits,positive⟩,observed,unique,0,opening,by omega,gross,
        by simpa only [Nat.sub_eq_zero_of_le enough] using net⟩⟩
    have closed := CompensatedPerformanceConsistency.status_result m cut known valid
    rw [total] at closed
    exact ⟨valid,closed⟩

end Obligations.Audit.DeliveryParagraphs
