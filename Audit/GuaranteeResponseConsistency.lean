import Obligations.GuarantorLiability
import Obligations.Consistency

namespace Obligations.Audit.GuaranteeResponseConsistency
open IndependentGuarantee GuaranteeResponse Variation Consistency

def stop (s : Suspension K) : Moment := if s.actualEnd.before s.act.cap then s.actualEnd else s.act.cap

private theorem before_stop (s : Suspension K) (t : Moment) :
    t.before (stop s) = true ↔ t.before s.actualEnd = true ∧ t.before s.act.cap = true := by
  unfold stop
  split <;> simp_all [Surety.Moment.before] <;> omega

private theorem continuing (s : Suspension K) (t : Moment) (start : t.before s.act.start = false)
    (active : t.before (stop s) = true) (lawful : s.authority s.act.start = .justified) :
    s.authority t = .justified := by
  have limits := (before_stop s t).mp active
  have during : s.inForce t = true := by simp [Suspension.inForce,byTime,start,limits.1]
  unfold Suspension.authority at *
  simp [during,limits.2]
  split at lawful <;> simp_all

theorem disposition_during_or_after (r : Examination.Report K P) (s : Suspension K)
    (debt : Obligation P (Transfer K)) (proper : r.refusalReasons = []) (balance : r.outstanding = some debt)
    (started : r.asOf.before s.act.start = false) (positive : s.act.start.before s.actualEnd = true)
    (lawful : s.authority s.act.start = .justified) :
    disposition r (some s) = if r.asOf.before (stop s) then .suspended debt (stop s) else .payAfterHold debt := by
  cases b : r.asOf.before (stop s) with
  | true =>
    have bounds := (before_stop s r.asOf).mp b
    have authority := continuing s r.asOf started b lawful
    simp [disposition,proper,balance,started,Suspension.inForce,byTime,bounds.1,bounds.2,authority,stop,List.isEmpty,Id.run]
  | false =>
    have ended : (s.inForce r.asOf && r.asOf.before s.act.cap) = false := by
      cases one : r.asOf.before s.actualEnd <;> cases two : r.asOf.before s.act.cap <;>
        simp_all [Suspension.inForce,byTime]
      have impossible := (before_stop s r.asOf).mpr ⟨one,two⟩
      simp_all
    simp [disposition,proper,balance,started,ended,positive,lawful,List.isEmpty,Id.run]

structure HoldCase (K P : Type) where
  report : Examination.Report K P
  suspension : Suspension K
  debt : Obligation P (Transfer K)

inductive HoldFinding (K P : Type) where
  | recorded (r : Route K P)
  | ongoing | payable

def holdModel : Model (HoldCase K P) Unit Unit Unit (HoldFinding K P) (Route K P) where
  admissible a := let h := a.history
    h.report.asOf = a.cut ∧ h.report.refusalReasons = [] ∧ h.report.outstanding = some h.debt ∧
    h.report.asOf.before h.suspension.act.start = false ∧
    h.suspension.act.start.before h.suspension.actualEnd = true ∧
    h.suspension.authority h.suspension.act.start = .justified
  possible a o := let h := a.history
    (a.cut.before (stop h.suspension) = true → o = .suspended h.debt (stop h.suspension)) ∧
    (a.cut.before (stop h.suspension) = false → o = .payAfterHold h.debt)
  derives a _ _ f := let h := a.history
    match f with
    | .recorded r => disposition h.report (some h.suspension) = r
    | .ongoing => a.cut.before h.suspension.actualEnd = true ∧ a.cut.before h.suspension.act.cap = true
    | .payable => a.cut.before h.suspension.actualEnd = false ∨ a.cut.before h.suspension.act.cap = false
  satisfies o _ f := match f with
    | .recorded r => o = r
    | .ongoing => ∃ d t, o = .suspended d t
    | .payable => ∃ d, o = .payAfterHold d
  gap _ _ := False

theorem hold_realizable : JointlyRealizable (holdModel (K := K) (P := P)) := by
  intro a ⟨cut,proper,balance,started,positive,lawful⟩
  let h := a.history
  have eq := disposition_during_or_after h.report h.suspension h.debt proper balance started positive lawful
  rw [cut] at eq
  refine ⟨disposition h.report (some h.suspension),⟨fun yes => by simpa [yes] using eq,
    fun no => by simpa [no] using eq⟩,?_⟩
  intro _ _ f rule
  cases f with
  | recorded r => exact rule
  | ongoing => exact ⟨_,_,by simpa [(before_stop _ _).mpr rule] using eq⟩
  | payable =>
    have out : a.cut.before (stop h.suspension) = false := by
      cases atCut : a.cut.before (stop h.suspension) with
      | false => rfl
      | true =>
        have both := (before_stop _ _).mp atCut
        rcases rule with one | two <;> simp_all
    exact ⟨_,by simpa [out] using eq⟩

theorem hold_compatible : Compatible (holdModel (K := K) (P := P)) := joint_implies_compatible _ hold_realizable

namespace Liability
open GuarantorLiability

structure Account where
  interest : Nat
  sameDelayLoss : Nat
  otherLoss : Nat
  available : Option Nat
  conduct : Conduct
  credited : Nat

private def gross (a : Account) := max a.interest a.sameDelayLoss + a.otherLoss

private def charge (a : Account) :=
  applyLimit (a.interest + excessLoss a.interest a.sameDelayLoss + a.otherLoss) a.available a.conduct

/-- Возможные исходы установления умысла. При действующем ограничении
доступна только сумма в пределах неиспользованного лимита. -/
private def allowed (a : Account) (n : Nat) : Prop :=
  let full := gross a
  let capped := min full (a.available.getD full)
  match a.conduct with
  | .absenceOfIntentProved => n = capped
  | .intentional | .absenceNotProvedInCourt => n = full
  | .unresolved => n = capped ∨ n = full

theorem charge_exact (a : Account) (n : Nat) :
    charge a = .ok n ↔ allowed a n ∧ ∀ v, allowed a v → v = n := by
  unfold charge
  rw [noDoubleRecovery]
  cases avail : a.available with
  | none =>
    cases conduct : a.conduct <;>
      simp [applyLimit,gross,allowed,avail,conduct,Option.getD,pure,Except.pure,eq_comm]
  | some cap =>
    by_cases small : gross a ≤ cap
    · have h := small
      unfold gross at h
      cases conduct : a.conduct <;>
        simp [applyLimit,h,allowed,avail,conduct,Nat.min_eq_left small,gross,Option.getD,pure,Except.pure,eq_comm,h] <;> omega
    · have big : cap < gross a := Nat.lt_of_not_ge small
      have h := small
      unfold gross at h
      cases conduct : a.conduct <;>
        simp [applyLimit,h,allowed,avail,conduct,Option.getD,Nat.min_eq_right (Nat.le_of_lt big),pure,Except.pure,
          bind,Except.bind,throw,MonadExceptOf.throw,gross] <;> omega

inductive ChargeFinding where
  | assessed (n : Nat)
  | balance (n : Nat)
  | lowerBound (n : Nat)
  | upperBound (n : Nat)

def chargeModel : Model Account Unit Unit Unit ChargeFinding (Nat × Nat) where
  admissible _ := True
  possible a o := allowed a.history o.1 ∧ o.2 = o.1 - a.history.credited
  derives a _ _ f := let h := a.history
    match f with
    | .assessed n => charge h = .ok n
    | .balance n => ∃ v, charge h = .ok v ∧ n = v - h.credited
    | .lowerBound n => ∀ v, allowed h v → n ≤ v
    | .upperBound n => ∀ v, allowed h v → v ≤ n
  satisfies o _ f := match f with
    | .assessed n => o.1 = n
    | .balance n => o.2 = n
    | .lowerBound n => n ≤ o.1
    | .upperBound n => o.1 ≤ n
  gap a _ := ∃ x y, allowed a.history x ∧ allowed a.history y ∧ x ≠ y

theorem charge_realizable : JointlyRealizable chargeModel := by
  intro a _
  let h := a.history
  have candidate : ∃ v, allowed h v := by
    cases c : h.conduct <;> simp [allowed,c]
    exact ⟨_,Or.inr rfl⟩
  obtain ⟨v,hv⟩ := candidate
  refine ⟨(v,v-h.credited),⟨hv,rfl⟩,?_⟩
  intro _ _ f rule
  cases f with
  | assessed n => exact ((charge_exact _ _).mp rule).2 v hv
  | balance n =>
    obtain ⟨x,hx,rfl⟩ := rule
    exact congrArg (fun m => m - h.credited) (((charge_exact _ _).mp hx).2 v hv)
  | lowerBound n | upperBound n => exact rule v hv

theorem charge_compatible : Compatible chargeModel := joint_implies_compatible _ charge_realizable

end Liability

end Obligations.Audit.GuaranteeResponseConsistency
