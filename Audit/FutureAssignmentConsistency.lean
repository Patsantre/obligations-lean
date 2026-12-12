import Obligations.FutureClaim
import Obligations.Consistency

namespace Obligations.Audit.FutureAssignmentConsistency
open Surety (Moment)
open ClaimTransfer.Future Consistency

structure File (K P I : Type) where
  deal : Deal K P I
  right : Right K P I
  registry : Register K
  notBefore : Option Moment

private def clockFor (t : Option Moment) : Clock K :=
  match t with | none => .onAvailability | some m => .notBefore m

private def effective (f : File K P I) :=
  later f.right.available (later f.deal.agreed (f.notBefore.getD f.deal.agreed))

private theorem reached_later (a b t : Moment) :
    t.before (later a b) = false ↔ t.before a = false ∧ t.before b = false := by
  unfold later
  split <;> simp_all [Surety.Moment.before] <;> omega

variable [DecidableEq K] [DecidableEq P] [DecidableEq I]

private def supported (f : File K P I) (cut known : Moment) : Prop :=
  known.before cut = false ∧ f.registry.completeThrough.before known = false ∧
  f.right.available.before f.right.arose = false ∧ f.right.claim.creditor = f.deal.assignor ∧
  f.deal.description.covers f.right = true ∧ f.deal.description.selection = .each ∧
  f.deal.statute = none ∧ f.deal.clock = clockFor f.notBefore

private def due (f : File K P I) (cut : Moment) : Prop :=
  cut.before f.right.available = false ∧ cut.before f.deal.agreed = false ∧
  ∀ t, f.notBefore = some t → cut.before t = false

private theorem schedule_eq (f : File K P I) (cut : Moment)
    (statute : f.deal.statute = none) (clock : f.deal.clock = clockFor f.notBefore) :
    f.deal.scheduled f.right f.registry cut = .ok (some (effective f)) :=
  f.deal.scheduledByDate _ _ _ _ statute clock

theorem stage_iff (f : File K P I) (cut known : Moment) (valid : supported f cut known) (stamp : Moment) :
    f.deal.stage f.right f.registry cut known = .ok (.identified (f.right.kind f.deal.agreed) stamp) ↔
      due f cut ∧ stamp = effective f := by
  obtain ⟨ordered,complete,arose,holder,description,selection,statute,clock⟩ := valid
  have reached : cut.before (effective f) = false ↔ due f cut := by
    unfold effective due
    rw [reached_later,reached_later]
    cases t : f.notBefore <;> simp [Option.getD,t]
  have origin : cut.before f.right.available = false → cut.before f.right.arose = false := by
    simp [Surety.Moment.before] at arose ⊢
    omega
  by_cases ready : due f cut
  · have stampKnown := reached.mpr ready
    simp [Deal.stage,ordered,complete,arose,holder,description,selection,origin ready.1,ready.1,ready.2.1,
      schedule_eq _ _ statute clock,stampKnown,Register.identifies,bind,Except.bind,pure,Except.pure,ready,eq_comm]
  · have waiting : cut.before (effective f) = true := by
      cases h : cut.before (effective f) <;> simp_all
    cases early : cut.before f.right.arose <;> cases unavailable : cut.before f.right.available <;>
      cases unsigned : cut.before f.deal.agreed <;>
      simp [Deal.stage,ordered,complete,arose,holder,description,selection,early,unavailable,unsigned,
        schedule_eq _ _ statute clock,waiting,bind,Except.bind,pure,Except.pure,ready]

private def expected (f : File K P I) (cut : Moment) : Stage :=
  if cut.before f.right.arose then .notArisen
  else if cut.before f.right.available then .notAcquired
  else if cut.before f.deal.agreed then .beforeAgreement
  else if cut.before (effective f) then .awaitingTransfer
  else .identified (f.right.kind f.deal.agreed) (effective f)

theorem stage_result (f : File K P I) (cut known : Moment) (valid : supported f cut known) :
    f.deal.stage f.right f.registry cut known = .ok (expected f cut) := by
  obtain ⟨ordered,complete,arose,holder,description,selection,statute,clock⟩ := valid
  cases early : cut.before f.right.arose <;> cases unavailable : cut.before f.right.available <;>
    cases unsigned : cut.before f.deal.agreed <;> cases waiting : cut.before (effective f) <;>
    simp [Deal.stage,expected,ordered,complete,arose,holder,description,selection,early,unavailable,unsigned,
      schedule_eq _ _ statute clock,waiting,Register.identifies,bind,Except.bind,pure,Except.pure]

inductive Finding where
  | recorded (v : Except Problem Stage)
  | identified (t : Moment)
  | premature

def model : Model (File K P I) Unit ClaimTransfer.ExerciseTerms Unit Finding Stage where
  admissible a := supported a.history a.cut a.knownThrough
  possible a o := o = expected a.history a.cut ∧ ∀ t,
    o = .identified (a.history.right.kind a.history.deal.agreed) t ↔ due a.history a.cut ∧ t = effective a.history
  derives a exercise _ result := let f := a.history
    match result with
    | .recorded value => value = f.deal.stage {f.right with exercise} f.registry a.cut a.knownThrough
    | .identified t => due f a.cut ∧ t = effective f
    | .premature => ¬ due f a.cut
  satisfies o _ result := match result with
    | .recorded v => v = .ok o
    | .identified t => ∃ k, o = .identified k t
    | .premature => ∀ k t, o ≠ .identified k t
  gap _ _ := False

theorem future_realizable : JointlyRealizable (model (K := K) (P := P) (I := I)) := by
  intro a valid
  let f := a.history
  have eq := stage_result f a.cut a.knownThrough valid
  have exactTime (t : Moment) := stage_iff f a.cut a.knownThrough valid t
  simp only [eq,Except.ok.injEq] at exactTime
  refine ⟨_,⟨rfl,exactTime⟩,?_⟩
  intro exercise _ finding rule
  cases finding with
  | recorded v => exact rule.trans eq
  | identified t => exact ⟨_,(exactTime t).mpr rule⟩
  | premature =>
    intro k t hit
    have timing : ∀ k t, expected f a.cut = .identified k t → k = f.right.kind f.deal.agreed := by
      intro k t
      unfold expected
      repeat' split <;> simp_all
    have kind := timing k t hit
    subst k
    exact rule ((exactTime t).mp hit).1

theorem future_compatible : Compatible (model (K := K) (P := P) (I := I)) :=
  joint_implies_compatible _ future_realizable

end Obligations.Audit.FutureAssignmentConsistency
