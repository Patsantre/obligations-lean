import Audit.BookActRegisterPlan
namespace Obligations.Audit.BookActRegister
open UnilateralExercise UnilateralConsistency BookTerms
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

open Consistency Composition

def evaluation (h : FileAct) (r : Reading) (day : Nat) : Assessment FileAct Reading :=
  ⟨h,⟨day,0⟩,⟨day,0⟩,r⟩

def lawful (h : FileAct) (r : Reading) (day : Nat) (z : Answer) :=
  Witness exerciseModel (evaluation h r day) ⟨z.1,z.2⟩

theorem lawfulExact (h : FileAct) (r : Reading) (day : Nat) (z : Answer) :
    lawful h r day z ↔ z = answer h r day := by
  have unique (y : UnilateralConsistency.Outcome)
      (w : Witness exerciseModel (evaluation h r day) y) :
      (y.effective,y.incurred) = answer h r day := by
    refine Prod.ext (w.2 () .exercise (.effect _) rfl).symm ?_
    change y.incurred = assessedFee h day r
    cases e : assessedFee h day r with
    | some n => exact w.2 () .payment (.fee n) e
    | none =>
      apply w.1.2.2.1.mpr
      rw [← w.2 () .exercise (.effect _) rfl]
      cases r <;> simp [evaluation,assessedFee,and_assoc] at e ⊢
      exact e
  constructor
  · exact fun w => unique _ w
  intro eq
  obtain ⟨y,w⟩ := exercise_realizable (evaluation h r day)
    (by simp [evaluation,exerciseModel,Surety.Moment.before])
  rw [eq,← unique y w]
  exact w

inductive Version where
  | ordinary (h : FileAct) (r : Reading)
  | annual (monthly wait received : Nat) (r : Reading)
  | personal (g : Grant) (delivery : Delivery) (proper extendClause : Bool)

def privatePlan (g : Grant) (delivery : Delivery) (proper ext : Bool) : Plan :=
  if proper && (resolve ext bothPrivate g).isSome then
    delivery.day.map fun t => (t + g.noticeDays,some 0)
  else none

theorem privateExact (g : Grant) (delivery : Delivery) (proper : Bool) :
    privatePlan g delivery proper true ≠ privatePlan g delivery proper false ↔
      proper = true ∧ delivery.day ≠ none ∧ g.direct = .none ∧ g.clause = true ∧
        g.clauseOtherwiseValid = true ∧ g.speciallyPermittedClause = false := by
  rw [← privateSplit]
  cases e : delivery.day <;> cases proper <;> cases a : g.direct <;>
    simp [privatePlan,e,resolve,a,bothPrivate]
  all_goals cases g.clause <;> cases g.clauseOtherwiseValid <;> cases g.speciallyPermittedClause <;> simp

def plan : Version → Plan
  | .ordinary h r => schedule h r
  | .annual n w t _ => some (t+w,some n)
  | .personal g d b ext => privatePlan g d b ext

def ready : Version → Bool
  | .personal g _ _ _ => g.agreedFee == 0
  | _ => true

def complies (v : Version) (d : Nat) (z : Answer) : Prop :=
  match v with
  | .ordinary h r => lawful h r d z ∧ ∃ o, authority h o ∧
      (z.1 = true ↔ (∃ k, o = some k) ∧ ∃ t, h.notice.delivery.day = some t ∧
        h.notice.exerciseOtherwiseProper = true ∧ t + (h.agreement.grant h.notice.act).noticeDays ≤ d)
  | .annual n w t r => lawful (subscription n w (.received t)) r d z
  | .personal g del b ext =>
    g.agreedFee = 0 ∧ z.2 = some 0 ∧ (z.1 = true ↔
      b = true ∧ (∃ o, resolve ext bothPrivate g = some o) ∧
      ∃ t, del.day = some t ∧ t + g.noticeDays ≤ d)

theorem compliesExact (v : Version) (d : Nat) (z : Answer) :
    complies v d z ↔ ready v = true ∧ z = atDay (plan v) d := by
  cases v with
  | ordinary h r =>
    simp only [complies,authorityExact,lawfulExact,ready,plan,scheduleExact,true_and]
    constructor
    · exact fun k => k.1
    rintro rfl
    refine ⟨rfl,_,rfl,?_⟩
    rw [answer]
    change h.agreement.inEffect h.notice d = true ↔ _
    rw [effect_iff]
    constructor
    · rintro ⟨k,t,e,u⟩
      exact ⟨⟨k,e⟩,t,u⟩
    rintro ⟨⟨k,e⟩,t,u⟩
    exact ⟨k,t,e,u⟩
  | annual n w t r =>
    simp only [complies,lawfulExact]
    unfold answer
    rw [subscription_exact]
    by_cases k : t+w ≤ d <;>
      simp [subscription,Agreement.inEffect,Agreement.effectiveDay,Agreement.origin,
        Delivery.day,k,ready,plan,atDay]
  | personal g del b ext =>
    rcases z with ⟨a,y⟩
    cases a <;> cases b <;> cases e : del.day <;> cases f : resolve ext bothPrivate g <;>
      simp [complies,ready,atDay,plan,privatePlan,e,f]
    all_goals split <;> simp_all [and_comm,and_left_comm] <;> omega

end Obligations.Audit.BookActRegister
