import Audit.BookOrderMixedStageJoint
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

def count {A : Type} (p : A → Bool) (xs : List A) := (xs.filter p).length
theorem count_cons {A : Type} (p : A → Bool) (x : A) (xs : List A) :
    count p (x :: xs) = (if p x then 1 else 0) + count p xs := by
  cases h : p x <;> simp [count,List.filter,h,Nat.add_comm]
theorem count_append {A : Type} (p : A → Bool) (xs ys : List A) :
    count p (xs ++ ys) = count p xs + count p ys := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih => rw [List.cons_append,count_cons,count_cons p x xs,ih,Nat.add_assoc]

theorem positive {A : Type} (p : A → Bool) (xs : List A) (x : A)
    (m : x ∈ xs) (yes : p x = true) : 0 < count p xs := by
  have hit := List.mem_filter.mpr ⟨m,yes⟩
  unfold count
  cases eq : xs.filter p <;> simp [eq] at hit ⊢

theorem onceDate (t : Moment) (xs : List Moment) :
    count (· == t) xs.eraseDups ≤ 1 := by
  let p := fun x => x == t
  have rev (zs : List Moment) : count p zs.reverse = count p zs := by
    induction zs with
    | nil => rfl
    | cons x zs ih =>
      rw [List.reverse_cons,count_append,ih,count_cons,count_cons]
      simp [show count p [] = 0 from rfl,Nat.add_comm]
  have loop (ys zs : List Moment) (ok : count p zs ≤ 1) :
      count p (List.eraseDups.loop ys zs) ≤ 1 := by
    induction ys generalizing zs with
    | nil => rwa [List.eraseDups.loop,rev]
    | cons y ys ih =>
      rw [List.eraseDups.loop]
      cases h : zs.elem y with
      | true => exact ih _ ok
      | false =>
        apply ih
        rw [count_cons]
        by_cases eq : y = t
        · subst y
          have gone : count p zs = 0 := by
            clear ok
            induction zs with
            | nil => rfl
            | cons z zs inner =>
              rw [List.elem] at h
              split at h
              · contradiction
              rename_i ne
              simp at ne
              rw [count_cons,inner h]
              simp [p,ne,Ne.symm ne]
          simp [gone,p]
        simp [p,eq,ok]
  exact loop xs [] (Nat.zero_le _)

theorem sortCount (insert : Moment → List Moment → List Moment)
    (nil : ∀ t, insert t [] = [t])
    (step : ∀ t u xs, insert t (u :: xs) =
      if t.before u then t :: u :: xs else u :: insert t xs)
    (p : Moment → Bool) (xs : List Moment) :
    count p (xs.foldr insert []) = count p xs := by
  have one (x : Moment) (ys : List Moment) :
      count p (insert x ys) = count p (x :: ys) := by
    induction ys with
    | nil => rw [nil]
    | cons y ys ih =>
      rw [step]
      split
      · rfl
      rw [count_cons,ih,count_cons p x (y :: ys),count_cons p y ys,count_cons p x ys]
      omega
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons,one,count_cons,ih,count_cons]


def onDay (t : Moment) (x : Stage P) := x.effective == t

private theorem scan (t : Moment) (f : Moment → Stages P →
    Except (Damages.Issue String) (ForInStep (Stages P))) (xs : List Moment) (ys zs : Stages P)
    (step : ∀ a acc, ∃ next, f a acc = .ok (.yield next) ∧
      count (onDay t) next ≤ (if a == t then 1 else 0) + count (onDay t) acc)
    (run : List.forIn.loop f xs ys = .ok zs) :
    count (onDay t) zs ≤ count (· == t) xs + count (onDay t) ys := by
  induction xs generalizing ys with
  | nil => cases run; simp [count]
  | cons a xs ih =>
    obtain ⟨next,h,ok⟩ := step a ys
    rw [List.forIn.loop,h] at run
    have le := ih next run
    rw [count_cons]
    omega

private theorem calendar (t : Moment) (f : Moment → Stages P →
    Except (Damages.Issue String) (ForInStep (Stages P))) (xs : List Moment) (zs : Stages P)
    (insert : Moment → List Moment → List Moment)
    (nil : ∀ u, insert u [] = [u])
    (step : ∀ u v ys, insert u (v :: ys) =
      if u.before v then u :: v :: ys else v :: insert u ys)
    (run : List.forIn.loop f (xs.eraseDups.foldr insert []) [] = .ok zs)
    (small : ∀ a acc, ∃ next, f a acc = .ok (.yield next) ∧
      count (onDay t) next ≤ (if a == t then 1 else 0) + count (onDay t) acc) :
    count (onDay t) zs ≤ 1 := by
  have le := scan t _ _ _ _ small run
  rw [sortCount _ nil step,show count (onDay t) ([] : Stages P) = 0 from rfl,Nat.add_zero] at le
  exact Nat.le_trans le (onceDate _ _)


theorem uniqueDate (t seen : Moment) (b : Discharge.Book String P) (n : Setoff.Notice P)
    (xs : Stages P) (run : n.stages b seen = .ok xs) : count (onDay t) xs ≤ 1 := by
  suffices safe : Safe (fun ys => count (onDay t) ys ≤ 1) (n.stages b seen) from safe _ run
  have empty : count (onDay t) ([] : Stages P) ≤ 1 := Nat.zero_le _
  unfold Setoff.Notice.stages
  cases n.delivered <;> simp only [seq,branch,done,empty,implies_true,true_and]
  intros
  rename_i out h
  refine calendar t _ _ _ _ ?_ ?_ h ?_
  · intro; rfl
  · intros; rfl
  intro a acc
  cases ht : seen.before a <;> simp only [ht,Bool.false_eq_true,if_false,if_true]
  · split
    · exact ⟨_,rfl,by rw [count_cons]; exact Nat.le_refl _⟩
    exact ⟨_,rfl,Nat.le_add_left _ _⟩
  exact ⟨_,rfl,Nat.le_add_left _ _⟩

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
