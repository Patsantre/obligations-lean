import Obligations.PerformanceActors
import Obligations.Consistency

namespace Obligations.Audit.PerformerConsistency
open PerformanceActors Damages Consistency
open Surety (Moment)
open ThirdPartyPayment (Circumstance)

structure History (K P : Type) where
  act : Conduct K P
  direct : Option K

private def supported (h : History K P) (cut known : Moment) : Prop :=
  let x := h.act
  let s := x.service
  known.before cut = false ∧ x.ref.occurred.before x.when = false ∧
  s.ends.any (·.before s.starts) = false ∧ cut.before x.ref.occurred = false ∧
  x.performer ≠ x.ref.debtor ∧ x.performer ≠ x.ref.creditor ∧
  s.contract = x.ref.contract ∧ s.duty = x.ref.duty ∧ s.debtor = x.ref.debtor ∧
  s.performer = x.performer ∧ x.when.before s.starts = false ∧
  s.ends.any (fun last => !x.when.before last) = false ∧
  s.established.atTime known = some true ∧ x.inPerformance.atTime known = some true ∧
  x.causedBreach.atTime known = some true ∧
  match s.role with
  | .employee => True
  | .thirdParty e => e ≠ .absent ∧
    match x.directRule with
    | none => h.direct = none
    | some law => law.ref = x.ref ∧ law.performer = x.performer ∧
      ∃ b, law.applies.atTime known = some b ∧ h.direct = (if b then some law.provision else none)

private def expected (h : History K P) : Attribution K P :=
  match h.act.service.role, h.direct with
  | .employee,_ => ⟨h.act.ref,.employee⟩
  | .thirdParty _,none => ⟨h.act.ref,.entrusted⟩
  | .thirdParty _,some k => ⟨{h.act.ref with debtor := h.act.performer},.directByLaw k⟩

theorem resolve_actor [DecidableEq K] [DecidableEq P] (h : History K P) (cut known : Moment)
    (ok : supported h cut known) : h.act.resolve cut known = .ok (some (expected h)) := by
  obtain ⟨dated,occurred,ends,started,debtor,creditor,contract,duty,principal,worker,active,
    last,established,performance,cause,rule⟩ := ok
  cases role : h.act.service.role with
  | employee =>
    simp [Conduct.resolve,expected,role,dated,occurred,ends,started,debtor,creditor,contract,
      duty,principal,worker,active,last,established,performance,cause]
    rfl
  | thirdParty e =>
    simp only [role] at rule
    obtain ⟨entrusted,law⟩ := rule
    cases entry : h.act.directRule with
    | none =>
      simp only [entry] at law
      simp [Conduct.resolve,expected,role,dated,occurred,ends,started,debtor,creditor,contract,
        duty,principal,worker,active,last,established,performance,cause,entrusted,entry,law,
        DefectiveDelivery.respondent]
      rfl
    | some l =>
      simp only [entry] at law
      obtain ⟨ref,actor,b,applies,direct⟩ := law
      cases b <;> simp [Conduct.resolve,expected,role,dated,occurred,ends,started,debtor,creditor,
        contract,duty,principal,worker,active,last,established,performance,cause,entrusted,
        entry,ref,actor,applies,direct,DefectiveDelivery.respondent] <;> rfl

inductive Finding (K P : Type) where
  | claim (r : Ref K P)
  | ground (g : Ground K)

def model (K P : Type) [DecidableEq K] [DecidableEq P] :
    Model (History K P) Unit Unit Unit (Finding K P) (Attribution K P) where
  admissible a := supported a.history a.cut a.knownThrough
  possible a o := o = expected a.history
  derives a _ _ f := ∃ out, a.history.act.resolve a.cut a.knownThrough = .ok (some out) ∧
    match f with
    | .claim r => r = out.claim
    | .ground g => g = out.ground
  satisfies o _ f := match f with
    | .claim r => r = o.claim
    | .ground g => g = o.ground
  gap _ _ := False

theorem actor_realizable [DecidableEq K] [DecidableEq P] : JointlyRealizable (model K P) := by
  intro a ok
  refine ⟨_,rfl,?_⟩
  intro _ _ f law
  obtain ⟨out,resolved,derived⟩ := law
  rw [resolve_actor a.history a.cut a.knownThrough ok] at resolved
  cases resolved
  cases f <;> exact derived

end Obligations.Audit.PerformerConsistency
