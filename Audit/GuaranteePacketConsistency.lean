import Obligations.GuaranteeReview
import Obligations.GuaranteePresentationExamples
import Obligations.Consistency

namespace Obligations.Audit.GuaranteePacketConsistency
open IndependentGuarantee Presentation Examination PerformanceTerm Consistency
open Surety (Moment)

structure PacketCase (K P : Type) where
  file : Variation.File K P
  demandId : K
  raw : Filing K P
  terms : Terms K P
  times : Times
  filed : Moment
  received : Moment
  window : Window

variable [DecidableEq K] [DecidableEq P]

private def supported (h : PacketCase K P) (cut : Moment) : Prop :=
  let f := h.file
  let c := f.caseData
  let g := h.terms
  let raw := h.raw
  f.originalTerms = .ok g ∧ c.filing f.original.id h.demandId (some (.atMoment cut)) = .ok raw ∧
  raw.inspect g.presentation (.atMoment cut) = .ok (.assembled h.times) ∧
  raw.main.guarantee = g.id ∧ raw.subject = g.subject ∧ raw.main.toParty = g.guarantor ∧
  raw.main.fromParty = g.beneficiary ∧ raw.ground = g.callEvent ∧
  c.filedAt raw g.presentation h.times (.atMoment cut) = .ok (.atTime h.filed) ∧
  c.windowAt g (.atMoment h.filed) = .ok (some h.window) ∧
  h.times.arrived = .atTime h.received ∧
  raw.requestArrival (.atMoment cut) = .ok (.atTime h.received) ∧ raw.additions.filter raw.related = []

private def timely (h : PacketCase K P) : Prop :=
  h.filed.day < h.window.last ∨
    (h.filed.day = h.window.last ∧ ∀ n, h.terms.presentation.lastOrdinal = some n → h.filed.withinDay ≤ n)

private theorem timely_iff (h : PacketCase K P) :
    h.terms.presentation.withinDeadline h.window.last h.filed = true ↔ timely h := by
  cases limit : h.terms.presentation.lastOrdinal <;> simp [Policy.withinDeadline,timely,limit,Option.all]

private def assess (h : PacketCase K P) (cut : Moment) : Except IndependentGuarantee.Issue (Presentation.Assessment K) := do
  let record ← (h.raw.inspect h.terms.presentation (.atMoment cut)).mapError IndependentGuarantee.Issue.presentation
  h.terms.assessPresentation h.file.caseData h.raw record (.atMoment cut)

theorem packet_result (h : PacketCase K P) (cut : Moment) (valid : supported h cut) :
    assess h cut = .ok (if h.terms.presentation.withinDeadline h.window.last h.filed then
        .complete h.filed h.received else .outsidePeriod) ∧
    schedule h.file h.demandId cut =
      (reviewWindow h.terms.reviewDays h.file.caseData.calendar h.received).map (Schedule.running h.received) := by
  obtain ⟨terms,selected,material,instrument,subject,address,sender,event,filed,window,got,arrival,alone⟩ := valid
  refine ⟨?_,schedule_received_packet _ _ _ _ _ _ selected terms address arrival alone⟩
  cases deadline : h.terms.presentation.withinDeadline h.window.last h.filed <;>
    simp [assess,Terms.assessPresentation,material,instrument,subject,address,sender,event,filed,window,got,
      Policy.atFiling,deadline,pure,Except.pure,bind,Except.bind,Except.mapError]

private def periodSpec (h : PacketCase K P) (r : Except Examination.Issue Examination.Schedule) : Prop :=
  let n := h.terms.reviewDays.getD 5
  let cal := h.file.caseData.calendar
  if 0 < n ∧ n ≤ 30 then ∃ w, r = .ok (.running h.received w) ∧
    w.first = h.received.day + 1 ∧ h.received.day + n ≤ w.last ∧
    w.last ∉ cal.closedDays ∧ ∀ k, h.received.day + n ≤ k → k < w.last → k ∈ cal.closedDays
  else r = .error (.reviewClause n)

private theorem review_spec (h : PacketCase K P) : periodSpec h
    ((reviewWindow h.terms.reviewDays h.file.caseData.calendar h.received).map (Schedule.running h.received)) := by
  unfold periodSpec reviewWindow
  dsimp only
  split
  next valid =>
    simp [valid,pure,Except.pure,Except.map,Allowance.window,Window.extendEnd]
    exact h.file.caseData.calendar.firstOpenAtOrAfter _
  next invalid => simp [invalid,Except.map,throw,MonadExceptOf.throw]

inductive Finding (K : Type) where
  | presentation (result : Except IndependentGuarantee.Issue (Presentation.Assessment K))
  | review (result : Except Examination.Issue Examination.Schedule)
  | timely | late

def model : Model (PacketCase K P) Unit Unit Unit (Finding K)
    (Except IndependentGuarantee.Issue (Presentation.Assessment K) × Except Examination.Issue Examination.Schedule) where
  admissible a := supported a.history a.cut
  possible a o := periodSpec a.history o.2 ∧
    (o.1 = .ok (.complete a.history.filed a.history.received) ↔ timely a.history) ∧
    (o.1 = .ok .outsidePeriod ↔ ¬ timely a.history)
  derives a _ _ result := match result with
    | .presentation r => assess a.history a.cut = r
    | .review r => schedule a.history.file a.history.demandId a.cut = r
    | .timely => timely a.history
    | .late => ¬ timely a.history
  satisfies o _ result := match result with
    | .presentation r => o.1 = r
    | .review r => o.2 = r
    | .timely => ∃ f d, o.1 = .ok (.complete f d)
    | .late => o.1 = .ok .outsidePeriod
  gap _ _ := False

theorem packet_realizable : JointlyRealizable (model (K := K) (P := P)) := by
  intro a valid
  let h := a.history
  obtain ⟨presentation,period⟩ := packet_result h a.cut valid
  refine ⟨(assess h a.cut,schedule h.file h.demandId a.cut),?_,?_⟩
  · change periodSpec h _ ∧ (_ ↔ _) ∧ (_ ↔ _)
    refine ⟨period ▸ review_spec h,?_⟩
    change (assess h a.cut = _ ↔ timely h) ∧ (assess h a.cut = _ ↔ ¬ timely h)
    rw [presentation,← timely_iff]
    cases h.terms.presentation.withinDeadline h.window.last h.filed <;> simp
  · intro _ _ f rule
    cases f with
    | presentation _ | review _ => exact rule
    | timely => exact ⟨_,_,by simpa [(timely_iff h).mpr rule] using presentation⟩
    | late =>
      have no : h.terms.presentation.withinDeadline h.window.last h.filed = false := by
        cases value : h.terms.presentation.withinDeadline h.window.last h.filed with
        | false => rfl
        | true => exact (rule ((timely_iff h).mp value)).elim
      simpa [no] using presentation

theorem packet_compatible : Compatible (model (K := K) (P := P)) :=
  joint_implies_compatible _ packet_realizable

/-- Один и тот же доставленный конверт из контрольного дела. При замене
правила отправки на получение оценка предъявления меняется, срок ответа
банка остаётся привязан к фактическому получению. -/
theorem posted_or_received :
    let sent : Moment := ⟨20,17⟩
    let received : Moment := ⟨23,10⟩
    let original := GuaranteePresentationExamples.policy
    let post := GuaranteePresentationExamples.file original
    let delivery := GuaranteePresentationExamples.file {original with deadline := .receipt}
    let period : Window := ⟨24,28,by decide⟩
    post.filingStatus "Т" received = .ok (.complete sent received) ∧
    delivery.filingStatus "Т" received = .ok .outsidePeriod ∧
    schedule post "Т" received = .ok (.running received period) ∧
    schedule delivery "Т" received = .ok (.running received period) := by
  repeat' first | apply And.intro | rfl

end Obligations.Audit.GuaranteePacketConsistency
