import Audit.BookPropagationRegistry
namespace Obligations.Audit.BookPropagation
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H R K : Type} {V : K → Type}

private theorem count {X : Type} (xs : List X) (p q : X → Bool)
    (down : ∀ x, q x = true → p x = true) :
    (xs.filter q).length < (xs.filter p).length ∨
      ((xs.filter q).length = (xs.filter p).length ∧
        ∀ x ∈ xs, p x = true → q x = true) := by
  induction xs with
  | nil => exact .inr ⟨rfl,by simp⟩
  | cons x xs ih =>
    cases a : p x <;> cases b : q x
    all_goals simp only [List.filter_cons,a,b,if_true,Bool.false_eq_true,if_false,List.length_cons]
    · rcases ih with lt | ⟨e,ok⟩
      · exact .inl lt
      refine .inr ⟨e,?_⟩
      intro y mem
      rcases List.mem_cons.mp mem with rfl | m
      · simp [a]
      exact ok y m
    · have h := down x b
      simp [a] at h
    · left; rcases ih with lt | ⟨e,_⟩ <;> omega
    rcases ih with lt | ⟨e,ok⟩
    · exact .inl (Nat.succ_lt_succ lt)
    refine .inr ⟨congrArg Nat.succ e,?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact fun _ => b
    exact ok y m

variable (rows : I → List (Report K V))

variable (ids : List I) (cover : ∀ i, i ∈ ids)
def bound := (ids.bind rows).length

def unchanged (n : Nat) := ∀ i x, x ∈ rows i →
  respects (round rows n) x → respects (round rows (n+1)) x

theorem stops (all : ∀ i, i ∈ ids) : ∃ n ≤ bound rows ids, unchanged rows n := by
  let xs := ids.bind rows
  let f := fun n x => @decide (respects (round rows n) x) (Classical.propDecidable _)
  let size := fun n => (xs.filter (f n)).length
  have start : size 0 = bound rows ids := by
    have eq (ys : List (Report K V)) : ys.filter (f 0) = ys := by
      induction ys with
      | nil => rfl
      | cons x ys ih =>
        have yes : f 0 x = true := @decide_eq_true _ (Classical.propDecidable _) (show respects (round rows 0) x from fun _ _ _ => trivial)
        simp [List.filter_cons,yes,ih]
    exact congrArg List.length (eq xs)
  apply Classical.byContradiction
  intro no
  have step (n) (hn : n ≤ bound rows ids) : size (n+1) < size n := by
    have down (x) : f (n+1) x = true → f n x = true := by
      simp only [f,decide_eq_true_eq]
      exact fun h k v e => (h k v e).1
    rcases count xs (f n) (f (n+1)) down with lt | ⟨_,ok⟩
    · exact lt
    apply False.elim
    apply no
    refine ⟨n,hn,?_⟩
    intro i x hit ax
    have mem : x ∈ xs := (member_bind ..).mpr ⟨i,all i,hit⟩
    exact @of_decide_eq_true _ (Classical.propDecidable _) (ok x mem (@decide_eq_true _ (Classical.propDecidable _) ax))
  have small (n) (hn : n ≤ bound rows ids + 1) : size n + n ≤ bound rows ids := by
    induction n with
    | zero => omega
    | succ n ih =>
      have lt := step n (by omega)
      have prev := ih (by omega)
      omega
  have bad := small _ (Nat.le_refl _)
  omega

end Obligations.Audit.BookPropagation
