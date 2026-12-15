import Audit.BookDepositCutsComplete
import Audit.BookTriggerTests
namespace Obligations.Audit.BookTriggerCuts
open PerformanceTerm ConditionalPerformance UnilateralExercise BookTrigger
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {P A : Type} {a : Agreement P A}

structure Claim (a : Agreement P A) where
  notice : Notice a
  last : Nat
  now : Nat
  effective : Nat
  strict : Bool

abbrev History := Nat → List Trigger
variable (x : Claim a) (xs : History) (fs : List AbsenceFinding)

def day := x.notice.delivery.day.getD 0
def key := if x.strict then day x else x.now

def succeeds :=
  if x.strict then exercised a x.notice (xs x.now) fs x.last x.now x.effective ∧
    ∃ d, x.notice.delivery.day = some d ∧ result (xs d) fs d x.last = .met x.last
  else exercised a x.notice (xs x.now) fs x.last x.now x.effective

def enabled :=
  x.notice.delivery.day.isSome && decide (x.last ≤ day x) &&
  decide (a.effectiveDay x.notice = some x.effective) && decide (x.effective ≤ x.now) &&
  !(earliest x.now (xs x.now)).any (· ≤ x.last) &&
  (!x.strict || !(earliest (day x) (xs (day x))).any (· ≤ x.last))

theorem elapsed (n : Notice a) (d k : Nat) (h : n.delivery.day = some d)
    (e : a.effectiveDay n = some k) : d ≤ k := by
  cases b : a.origin n.act <;> cases c : n.exerciseOtherwiseProper <;>
    simp [Agreement.effectiveDay,b,h,c] at e
  omega

theorem enabledExact :
    enabled x xs = true ↔
    (∃ d, x.notice.delivery.day = some d ∧ x.last ≤ d) ∧
    a.effectiveDay x.notice = some x.effective ∧ x.effective ≤ x.now ∧
    ¬ byDate (xs x.now) x.now x.last ∧ (x.strict = true → ¬ byDate (xs (day x)) (day x) x.last) := by
  cases d : x.notice.delivery.day <;> cases b : x.strict <;>
    simp [enabled,b,day,d,← earliest_iff,and_assoc]

theorem keyExact :
    succeeds x xs fs ↔ enabled x xs = true ∧ covers fs (key x) x.last := by
  rw [enabledExact]
  cases b : x.strict with
  | false =>
    simp [succeeds,b,key,exercise_iff,and_assoc]
  | true =>
    simp only [succeeds,b,if_true,exercise_iff,key,met_iff]
    constructor
    · rintro ⟨⟨m,e,l,u,_⟩,d,h,w,v⟩
      rw [show day x = d by simp [day,h]]
      exact ⟨⟨m,e,l,u,fun _ => w⟩,v⟩
    rintro ⟨⟨⟨d,h,t⟩,e,l,u,w⟩,v⟩
    have eq : day x = d := by simp [day,h]
    rw [eq] at w v
    refine ⟨⟨⟨d,h,t⟩,e,l,u,?_⟩,d,h,w trivial,v⟩
    obtain ⟨f,m,j,k⟩ := v
    exact ⟨f,m,Nat.le_trans j (Nat.le_trans (elapsed _ _ _ h e) l),k⟩

theorem ready (ok : enabled x xs = true) :
    x.last ≤ key x ∧ ¬ byDate (xs (key x)) (key x) x.last := by
  obtain ⟨⟨d,h,t⟩,e,l,u,w⟩ := (enabledExact ..).mp ok
  have eq : day x = d := by simp [day,h]
  rw [key]
  split
  · exact ⟨eq.symm ▸ t,w (by assumption)⟩
  exact ⟨Nat.le_trans t (Nat.le_trans (elapsed _ _ _ h e) l),u⟩

end Obligations.Audit.BookTriggerCuts
