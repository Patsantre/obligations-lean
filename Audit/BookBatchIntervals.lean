import Audit.BookBatchStable
namespace Obligations.Audit.BookFill
variable {I : Type} (edge : I → I → Prop)

inductive Joined : I → I → Prop
  | self (i) : Joined i i
  | direct {i j} : edge i j → Joined i j
  | reverse {i j} : Joined i j → Joined j i
  | step {i j k} : Joined i j → Joined j k → Joined i k

variable (low high : I → Nat)
def overlaps := ∀ i j, Joined edge i j → low i ≤ high j

private theorem smallest (p : Nat → Prop) (n : Nat) (ok : p n) :
    ∃ k, p k ∧ ∀ j, p j → k ≤ j := by
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    by_cases earlier : ∃ j, p j ∧ j < n
    · obtain ⟨j,h,lt⟩ := earlier
      exact ih j lt h
    exact ⟨n,ok,fun j h => Nat.le_of_not_gt (fun lt => earlier ⟨j,h,lt⟩)⟩

theorem joined_equal {A : Type} (x : I → A) (agree : ∀ i j, edge i j → x i = x j)
    {i j : I} (path : Joined edge i j) : x i = x j := by
  induction path with
  | self => rfl
  | direct h => exact agree _ _ h
  | reverse _ ih => exact ih.symm
  | step _ _ a b => exact a.trans b

theorem intervals_exact :
    (∃ n : I → Nat, (∀ i, low i ≤ n i ∧ n i ≤ high i) ∧
      ∀ i j, edge i j → n i = n j) ↔ overlaps edge low high := by
  constructor
  · rintro ⟨n,bounds,agree⟩ i j path
    exact Nat.le_trans (bounds i).1 ((joined_equal edge n agree path).symm ▸ (bounds j).2)
  intro h
  let upper := fun i m => ∀ j, Joined edge j i → low j ≤ m
  have pick (i) := smallest (upper i) (high i) (fun j path => h j i path)
  let n := fun i => Classical.choose (pick i)
  have spec (i) : upper i (n i) ∧ ∀ k, upper i k → n i ≤ k := Classical.choose_spec (pick i)
  have mono {i j} (path : Joined edge i j) : n i ≤ n j :=
    (spec i).2 _ (fun k earlier => (spec j).1 k (.step earlier path))
  exact ⟨n,fun i => ⟨(spec i).1 i (.self i),(spec i).2 _ (fun j p => h j i p)⟩,
    fun _ _ e => Nat.le_antisymm (mono (.direct e)) (mono (.reverse (.direct e)))⟩

end Obligations.Audit.BookFill
