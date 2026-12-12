import Obligations.Consistency
import Obligations.TimingOfSale

namespace Obligations.Audit.EarlyPerformanceConsistency
open Consistency TimingOfSale PerformanceTerm

/-- Предложение единственного полного исполнения, надлежащего во всех
отношениях, кроме возможной преждевременности. Оценка на конец дня. -/
structure History where
  period : Window
  policy : EarlyPolicy
  arose : Nat
  formed : arose ≤ period.first
  offered : Nat
  accepted : Bool
  noAdverseConsequences : Bool

/-- На с. 68 автор ставит вопрос о добросовестности отказа.
Окончательная оценка поведения из одного отсутствия вреда не следует. -/
def review (h : History) : Bool :=
  !h.accepted && h.noAdverseConsequences &&
    classify h.period h.policy h.offered == .earlyWithoutRight

inductive Question where
  | timing | repeatedDemand | reviewRefusal | breachOfGoodFaith

structure Outcome where
  timing : TenderTiming
  stillDue : Bool
  reviewRefusal : Bool

inductive Finding where
  | timing (t : TenderTiming)
  | answer (b : Bool)

def duty (h : History) : DatedDuty Unit Unit :=
  ⟨⟨(),(),.perform ()⟩, h.period.last, earlyHistory h.offered h.accepted⟩

theorem earliest_iff (h : History) (arose : h.arose ≤ h.offered) :
    firstPayable h.period h.arose h.policy ≤ h.offered ↔
      classify h.period h.policy h.offered ≠ .earlyWithoutRight := by
  by_cases early : h.offered < h.period.first
  · cases p : h.policy.permits <;> simp [firstPayable,classify,early,p,arose,Nat.not_le_of_lt early]
  · have begun := Nat.le_of_not_lt early
    cases p : h.policy.permits <;> by_cases late : h.period.last < h.offered <;>
      simp [firstPayable,classify,early,p,arose,begun,late]

open SubstitutePerformance PaymentAllocation

/-- Когда остальные условия зачёта выполнены, возражение о преждевременности
и появление записи о зачёте используют одну и ту же границу. -/
theorem setoff_at_offer {sales : Sales K P I} (c : Case sales) (h : History)
    (same : (sales.contract c.side).dueDay = h.period.last)
    (z : Setoff (withPaymentPeriod c h.period same h.arose h.formed h.policy))
    (formed : h.arose ≤ h.offered) (activeReady : z.activeReadyFrom ≤ h.offered)
    (entitled : c.offer.mustAccept = true) (allowed : z.barred = false)
    (arrived : z.declaration.day = some delivered) (seen : delivered ≤ h.offered) :
    (z.eventAsOf h.offered).isSome = true ↔
      classify h.period h.policy h.offered ≠ .earlyWithoutRight := by
  rw [← earliest_iff h formed]
  have eligible : (withPaymentPeriod c h.period same h.arose h.formed h.policy).offer.mustAccept = true :=
    entitled
  simp [Setoff.eventAsOf,arrived,eligible,allowed,seen,Setoff.readyDay,
    earliestDayFeedsSetoff, Nat.max_le,activeReady]
  split <;> simp_all

def early : Model History Unit Unit Question Finding Outcome where
  admissible a := a.knownThrough.before a.cut = false ∧ a.history.arose ≤ a.history.offered ∧
    a.history.offered ≤ a.cut.day
  possible a o :=
    let h := a.history
    (o.timing ≠ .earlyWithoutRight ↔ firstPayable h.period h.arose h.policy ≤ h.offered) ∧
    (o.stillDue = true ↔ (duty h).DueAndOutstanding a.cut.day) ∧
    (o.reviewRefusal = true ↔ h.accepted = false ∧ h.noAdverseConsequences = true ∧
      h.offered < firstPayable h.period h.arose h.policy)
  derives a _ q f :=
    let h := a.history
    match q,f with
    | .timing,.timing t => t = classify h.period h.policy h.offered
    | .repeatedDemand,.answer b => b = (decide (h.period.last ≤ a.cut.day) && !h.accepted)
    | .reviewRefusal,.answer b => b = review h
    | _,_ => False
  satisfies o q f := match q,f with
    | .timing,.timing t => t = o.timing
    | .repeatedDemand,.answer b => b = o.stillDue
    | .reviewRefusal,.answer b => b = o.reviewRefusal
    | _,_ => False
  gap a q := match q with
    | .breachOfGoodFaith => review a.history = true
    | _ => False

theorem early_realizable : JointlyRealizable early := by
  intro a valid
  let h := a.history
  have threshold := earliest_iff h valid.2.1
  refine ⟨⟨classify h.period h.policy h.offered, decide (h.period.last ≤ a.cut.day) && !h.accepted,
    review h⟩, ⟨threshold.symm,?_,?_⟩,?_⟩
  · cases acc : a.history.accepted <;>
      simp [duty,DatedDuty.DueAndOutstanding,earlyHistory,acc,Nat.not_lt_of_ge valid.2.2,h]
  · have tooEarly : classify h.period h.policy h.offered = .earlyWithoutRight ↔
        h.offered < firstPayable h.period h.arose h.policy := by
      by_cases x : classify h.period h.policy h.offered = .earlyWithoutRight
      · exact ⟨fun _ => Nat.lt_of_not_ge (fun ge => threshold.mp ge x), fun _ => x⟩
      · exact ⟨fun eq => (x eq).elim,fun lt => (Nat.not_le_of_lt lt (threshold.mpr x)).elim⟩
    simp [review,tooEarly,and_assoc,h] at *
  · intro _ q f proof
    cases q <;> cases f <;> exact proof

theorem early_compatible : Compatible early :=
  joint_implies_compatible _ early_realizable

end Obligations.Audit.EarlyPerformanceConsistency
