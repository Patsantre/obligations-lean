import Obligations.Damages
import Obligations.Consistency

namespace Obligations.Audit.LiabilityCapConsistency
open Damages Consistency
open Surety (Moment)

structure History (K P : Type) where
  file : File K P
  statute : StatutoryMeasure K
  clause : CapClause K
  ceiling : Nat
  adhesion : Bool
  consumer : Bool
  intent : Bool

private def terms (h : History K P) : LimitTerms K P :=
  ⟨h.file.ref,some h.statute,some h.clause⟩

private def supported (h : History K P) (cut known : Moment) : Prop :=
  h.file.limit = .full ∧ h.file.limitTerms = some (terms h) ∧ h.statute.ceiling = some h.ceiling ∧
  cut.before h.clause.agreed = false ∧ h.clause.agreed.before h.file.ref.occurred = true ∧
  h.clause.adhesion.atTime known = some h.adhesion ∧ h.clause.consumerCreditor.atTime known = some h.consumer ∧
  h.clause.intentRecordClosed = none ∧ h.clause.intentionalBreach.atTime known = some h.intent ∧
  h.clause.otherBar.atTime known = some false

private def status (h : History K P) : ClauseStatus K :=
  if h.ceiling ≤ h.clause.cap then .noReduction
  else if h.adhesion || h.consumer then .void400 else if h.intent then .void401 else .applies

def effectiveCeiling (h : History K P) :=
  if h.adhesion || h.consumer || h.intent then h.ceiling else min h.ceiling h.clause.cap

theorem clause_result (h : History K P) (cut known : Moment) (valid : supported h cut known) :
    (terms h).clauseStatus cut known = status h := by
  obtain ⟨_,_,amount,clock,early,adhesion,consumer,closed,intent,other⟩ := valid
  cases a : h.adhesion <;> cases b : h.consumer <;> cases i : h.intent <;>
    by_cases reduces : h.ceiling ≤ h.clause.cap <;>
      simp [LimitTerms.clauseStatus,terms,status,amount,clock,early,adhesion,consumer,closed,intent,other,
        a,b,i,reduces,Option.any,Option.bind,Option.filter,Option.getD,Id.run]

theorem amount_result [DecidableEq K] [DecidableEq P] (h : History K P) (n : Nat)
    (cut known : Moment) (valid : supported h cut known) :
    h.file.boundedDamages n cut known = .ok (min n (effectiveCeiling h)) := by
  have checked := clause_result h cut known valid
  obtain ⟨full,attached,amount,_⟩ := valid
  have ref : (terms h).ref = h.file.ref := rfl
  have law : (terms h).statute = some h.statute := rfl
  have cl : (terms h).clause = some h.clause := rfl
  unfold File.boundedDamages LimitTerms.bound
  simp only [attached,ref,bne_self_eq_false,Bool.false_eq_true,if_false,full,law,cl,amount,Option.bind]
  rw [checked]
  by_cases reduces : h.ceiling ≤ h.clause.cap <;> cases a : h.adhesion <;> cases b : h.consumer <;> cases i : h.intent <;>
    simp [status,effectiveCeiling,reduces,a,b,i,Limit.apply,Option.elim,pure,Except.pure,bind,Except.bind,Nat.min_assoc] <;> omega

inductive Finding (K : Type) where
  | clause (v : ClauseStatus K)
  | award (v : Except (Issue K) Nat)

def model (K P : Type) [DecidableEq K] [DecidableEq P] :
    Model (History K P) Unit Unit Nat (Finding K) (ClauseStatus K × (Nat → Nat)) where
  admissible a := supported a.history a.cut a.knownThrough
  possible a o := o.1 = status a.history ∧ o.2 = (fun n => min n (effectiveCeiling a.history)) ∧
    (∀ n, o.2 n ≤ n ∧ o.2 n ≤ a.history.ceiling) ∧ (∀ n m, n ≤ m → o.2 n ≤ o.2 m)
  derives a _ n f := match f with
    | .clause v => v = (terms a.history).clauseStatus a.cut a.knownThrough
    | .award v => v = a.history.file.boundedDamages n a.cut a.knownThrough
  satisfies o n f := match f with
    | .clause v => v = o.1
    | .award v => v = .ok (o.2 n)
  gap _ _ := False

theorem limit_realizable [DecidableEq K] [DecidableEq P] : JointlyRealizable (model K P) := by
  intro a valid
  have ceiling : effectiveCeiling a.history ≤ a.history.ceiling := by unfold effectiveCeiling; split <;> omega
  refine ⟨(status a.history,fun n => min n (effectiveCeiling a.history)),⟨rfl,rfl,?_,?_⟩,?_⟩
  · intro n
    exact ⟨Nat.min_le_left .., Nat.le_trans (Nat.min_le_right ..) ceiling⟩
  · intro n m le
    dsimp
    omega
  · intro _ n f law
    cases f with
    | clause _ => exact law.trans (clause_result _ _ _ valid)
    | award _ => exact law.trans (amount_result _ n _ _ valid)

theorem limit_compatible [DecidableEq K] [DecidableEq P] : Compatible (model K P) := joint_implies_compatible _ limit_realizable

end Obligations.Audit.LiabilityCapConsistency
