import Audit.BookPromiseTail
namespace Obligations.Audit.BookPromise
open IndependentGuarantee
variable {K P : Type}

structure Observation (K : Type) where
  rule : Quantity K
  day : Nat
  expected : Nat

variable (r : Feed K)

def bound : List (Observation K) → Nat
  | [] => 0
  | o :: os => max (weight r o.day o.rule + o.expected + 1) (bound os)

def fits (os : List (Observation K)) (x : Nat) :=
  ∀ o ∈ os, o.rule.eval (fill r x) o.day = some o.expected

theorem limit (os : List (Observation K)) (o : Observation K) (m : o ∈ os) :
    weight r o.day o.rule + o.expected < bound r os := by
  induction os with
  | nil => contradiction
  | cons a xs ih =>
    rw [bound]
    rcases List.mem_cons.mp m with e|e
    · subst a; omega
    have := ih e
    omega

theorem tail_iff (os : List (Observation K)) (x : Nat) (h : bound r os ≤ x) :
    fits r os x ↔ fits r os (bound r os) := by
  unfold fits
  apply forall_congr'
  intro o
  apply forall_congr'
  intro m
  have b := limit r os o m
  rw [evaluates,evaluates]
  by_cases z : slope r o.day o.rule = 0
  · rw [constant_tail r o.day o.rule _ x (by omega) h z]
  have k := Nat.pos_of_ne_zero z
  have a := above r o.day o.rule _ _ b k
  have c := above r o.day o.rule x o.expected (by omega) k
  simp only [Option.some.injEq]
  omega

def through : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: through n

theorem contains (x n : Nat) : x ∈ through n ↔ x ≤ n := by
  induction n with
  | zero => simp [through]
  | succ n ih => simp only [through,List.mem_cons,ih]; omega

def solutions (os : List (Observation K)) :=
  (through (bound r os)).filter fun x =>
    os.all fun o => value r o.day x o.rule == o.expected

theorem member (os : List (Observation K)) (x : Nat) :
    x ∈ solutions r os ↔ x ≤ bound r os ∧ fits r os x := by
  simp [solutions,List.mem_filter,contains,List.all_eq_true,fits,evaluates,Nat.lt_succ_iff]

theorem exact (os : List (Observation K)) (x : Nat) :
    fits r os x ↔ min x (bound r os) ∈ solutions r os := by
  rw [member]
  by_cases e : x ≤ bound r os
  · simp [Nat.min_eq_left e,e]
  rw [Nat.min_eq_right (by omega),tail_iff r os x (by omega)]
  simp

theorem exists_iff (os : List (Observation K)) :
    (∃ x, fits r os x) ↔ solutions r os ≠ [] := by
  constructor
  · rintro ⟨x,h⟩ e
    have m := (exact r os x).mp h
    rw [e] at m
    contradiction
  intro h
  cases e : solutions r os with
  | nil => contradiction
  | cons x xs => exact ⟨x,((member r os x).mp (by rw [e]; simp)).2⟩

end Obligations.Audit.BookPromise
