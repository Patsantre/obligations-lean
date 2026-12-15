import Audit.BookTriggerConflict
namespace Obligations.Audit.BookTrigger
open PerformanceTerm ConditionalPerformance UnilateralExercise

variable {P A : Type} (a : Agreement P A) (notice : Notice a)
variable (xs : List Trigger) (fs : List AbsenceFinding) (last now : Nat)

def clause := omissionAt last (snapshot xs now) fs now

def exercised (k : Nat) := exerciseDay (clause xs fs last now) a notice now = .ok (some k)

theorem exercise_iff (k : Nat) :
    exercised a notice xs fs last now k ↔
      (∃ d, notice.delivery.day = some d ∧ last ≤ d) ∧
      a.effectiveDay notice = some k ∧ k ≤ now ∧ ¬ byDate xs now last ∧ covers fs now last := by
  rw [← met_iff]
  have only (d : Nat) (h : result xs fs now last = .met d) : last = d := by
    rw [result_rule] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> cases h; rfl
  unfold exercised exerciseDay
  have eq : (clause xs fs last now).status now = result xs fs now last := rfl
  rw [eq]
  cases h : result xs fs now last <;>
    simp [bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw]
  rename_i d
  have hd := only d h
  subst d
  cases notice.delivery.day <;> cases a.effectiveDay notice <;>
    simp [bind,Except.bind,pure,Except.pure]
  omega

/-- Additional reading with proof available upon delivery. -/
def evidencedAtDelivery (k : Nat) :=
  exercised a notice xs fs last now k ∧
    ∃ d, notice.delivery.day = some d ∧ result xs fs d last = .met last

theorem late_proof (k d : Nat) (delivered : notice.delivery.day = some d)
    (ok : exercised a notice xs fs last now k) :
    ¬ evidencedAtDelivery a notice xs fs last now k ↔ byDate xs d last ∨ ¬ covers fs d last := by
  simp only [evidencedAtDelivery,ok,true_and,delivered,Option.some.injEq,exists_eq_left,met_iff]
  by_cases h : byDate xs d last <;> simp [h]

end Obligations.Audit.BookTrigger
