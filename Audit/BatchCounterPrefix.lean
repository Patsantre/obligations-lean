import Audit.BatchCounterExact
namespace Obligations.Audit.BatchCounterPrefix
open BatchCounterTotals BatchCounterBands BatchCounterOrder BatchCounterSeries BatchSetoffTrace
open BatchSetoffSeries (File Case)
open Subsidiary (Portion)
variable {P Q R : Type} [DecidableEq P]

theorem front (vs : List (Posting P)) (day : Nat) :
    ∃ tail, vs = through day vs ++ tail ∧ ∀ v ∈ through day vs, v.row.day ≤ day := by
  induction vs with
  | nil => exact ⟨[],rfl,by simp [through]⟩
  | cons v vs ih =>
    obtain ⟨tail,eq,le⟩ := ih
    rw [through]
    split
    · rename_i h
      exact ⟨tail,congrArg (v :: ·) eq,by simpa using And.intro h le⟩
    exact ⟨v::vs,rfl,by simp⟩

theorem portions (k : BatchPayments.Debt P) (vs tail : List (Posting P)) :
    slices k (vs ++ tail) = slices k vs ++ slices k tail := by
  induction vs with
  | nil => rfl
  | cons v vs ih => by_cases h : v.target = k <;> simp [slices,h,ih,List.append_assoc]

theorem shorter (xs ys : List Portion) (n : Nat) (ok : check n (xs ++ ys) = true) :
    check n xs = true := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.cons_append,check,Bool.and_eq_true] at ok ⊢
    exact ⟨⟨ok.1.1,List.all_eq_true.mpr (fun x m => List.all_eq_true.mp ok.1.2 x
      ((ChoiceLossBook.mem_append ..).mpr (.inl m)))⟩,ih ok.2⟩

theorem appendBlocks (vs tail : List (Posting P)) (n : Nat) :
    ∃ bs, blocks n (vs ++ tail) = blocks n vs ++ bs := by
  induction vs generalizing n with
  | nil => exact ⟨_,rfl⟩
  | cons v vs ih =>
    obtain ⟨bs,h⟩ := ih (n+v.row.amount)
    exact ⟨bs,by rw [List.cons_append,blocks,blocks,h,List.cons_append]⟩

theorem firstBlocks (cash : Nat → Nat) (n i j : Nat) (bs tail : List Block)
    (ok : checked cash n n i j (bs ++ tail)) : checked cash n n i j bs := by
  induction bs generalizing i j with
  | nil => trivial
  | cons b bs ih =>
    rw [List.cons_append,checked] at ok
    rw [checked]
    exact ⟨ok.1,fun mem => ok.2.1 (by rw [List.map_append]; exact
      (ChoiceLossBook.mem_append ..).mpr (.inl mem)),ok.2.2.1,ih _ _ ok.2.2.2⟩

variable (f : File P Q R) (dir : Directory P) (a : Case P)

theorem verified (vs : List (Posting P)) (day : Nat) (ok : acceptable f vs) :
    acceptable f (through day vs) := by
  obtain ⟨tail,eq,_⟩ := front vs day
  rw [eq] at ok
  obtain ⟨ord,apart⟩ := ok
  obtain ⟨bs,h⟩ := appendBlocks (through day vs) tail 0
  rw [h] at ord
  refine ⟨firstBlocks _ _ _ _ _ _ ord,?_⟩
  intro k mem
  have yes := apart k (by rw [List.map_append]; exact (ChoiceLossBook.mem_append ..).mpr (.inl mem))
  rw [portions] at yes
  exact shorter _ _ _ yes

theorem later (cash : Nat → Nat) (n i j : Nat) (vs : List (Posting P))
    (ok : checked cash n n i j (blocks j vs)) : ∀ v ∈ vs, i ≤ v.row.day := by
  induction vs generalizing i j with
  | nil => simp
  | cons v vs ih =>
    rw [blocks,checked] at ok
    intro w m
    rcases List.mem_cons.mp m with rfl|mem
    · exact ok.1
    have h := ok.2.2.2
    simp only [Block.amount,counted] at h
    have le := ih _ _ h w mem
    have bottom : i ≤ v.row.day := ok.1
    exact Nat.le_trans bottom (Nat.le_trans (Nat.le_succ _) le)

end Obligations.Audit.BatchCounterPrefix
