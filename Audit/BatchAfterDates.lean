import Audit.BatchAssignedBook

namespace Obligations.Audit.BatchAfterDates
open BatchPayments BatchRepayments BatchMixedPayments BatchTitleBook
variable {P Q R : Type} [DecidableEq P]
variable (plan : String → Line P Q R) (docs : List String)
  (source : String → BatchRepayments.Payment P) (k : String) (start stop : Nat)

/-- Границы интервала по дням. Заявление датировано началом дня,
платёж датирован закрытием дня. -/
def interval (ids : List String) : List Nat :=
  collect plan docs stop source k
    (ids.filter (fun i => decide (start ≤ (source i).day)))

theorem partition (positive : 0 < start) (later : start ≤ stop) (ids : List String) :
    sum id (collect plan docs stop source k ids) =
      sum id (collect plan docs (start-1) source k ids) +
      sum id (interval plan docs source k start stop ids) := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    have early : (source i).day < start →
        eligible plan docs stop source i = eligible plan docs (start-1) source i := by
      intro lt
      have a : (source i).day ≤ stop := by omega
      have b : (source i).day ≤ start - 1 := by omega
      simp [eligible,a,b]
    have late : start ≤ (source i).day →
        eligible plan docs (start-1) source i = false := by
      intro ge
      have b : ¬ (source i).day ≤ start - 1 := by omega
      simp [eligible,b]
    unfold interval at *
    by_cases h : start ≤ (source i).day
    · simp only [List.filter,decide_eq_true h,if_true,collect,late h,Bool.false_and,
        Bool.false_eq_true,if_false]
      split <;> simp only [sum,ih] <;> omega
    · simp only [List.filter,decide_eq_false h,Bool.false_eq_true,if_false,collect,
        early (Nat.lt_of_not_ge h)]
      split <;> simp only [sum,ih] <;> omega

def through (ids : List String) (d : Nat) :=
  sum id (follow plan docs d source ids k)
def extra (ids : List String) :=
  sum id (interval plan docs source k start stop (BatchWires.unique ids))

theorem split (positive : 0 < start) (later : start ≤ stop) (ids : List String) :
    through plan docs source k ids stop = through plan docs source k ids (start-1) +
      extra plan docs source k start stop ids :=
  partition plan docs source k start stop positive later _

theorem monotone (ids : List String) (le : start ≤ stop) :
    through plan docs source k ids start ≤ through plan docs source k ids stop := by
  by_cases same : start = stop
  · rw [same]; exact Nat.le_refl _
  have s := split plan docs source k (start+1) stop (by omega) (by omega) ids
  simp only [Nat.add_sub_cancel] at s
  rw [s]
  exact Nat.le_add_right ..

theorem repeated (xs ys : List String) (i : String) (prior : i ∈ xs) :
    extra plan docs source k start stop (xs ++ i :: ys) =
      extra plan docs source k start stop (xs ++ ys) := by
  unfold extra
  rw [BatchStatement.repeat_id xs ys i prior]

end Obligations.Audit.BatchAfterDates
