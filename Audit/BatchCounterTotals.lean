import Audit.BatchCounterBook

namespace Obligations.Audit.BatchCounterTotals
open BatchPayments BatchCounterBands BatchCounterOrder BatchSetoffDates
variable {P : Type} [DecidableEq P]

def keys : List (Posting P) → List (Debt P)
  | [] => []
  | v::vs => if v.target ∈ keys vs then keys vs else v.target :: keys vs

def part (k : Debt P) (n : Nat) (j : Debt P) := if k = j then n else 0

theorem once (k : Debt P) (n : Nat) (vs : List (Posting P)) :
    sum (part k n) (keys vs) = (if k ∈ vs.map Posting.target then n else 0) ∧
    (k ∈ keys vs ↔ k ∈ vs.map Posting.target) := by
  induction vs with
  | nil => simp [keys,sum]
  | cons v vs ih =>
    simp only [keys,List.map_cons,List.mem_cons]
    split <;> rename_i mem
    · by_cases eq : k = v.target
      · subst k
        simp [ih.1,ih.2,ih.2.mp mem]
      · simp [eq,ih.1,ih.2]
    · by_cases eq : k = v.target
      · subst k
        have h := mt ih.2.mpr mem
        simp [sum,part,h,show sum (part v.target n) (keys vs) = 0 by simpa [h] using ih.1]
      · simp [sum,List.mem_cons,ih.1,ih.2,part,eq]

def through (d : Nat) : List (Posting P) → List (Posting P)
  | [] => []
  | v::vs => if v.row.day ≤ d then v :: through d vs else []

theorem add (v : Posting P) (vs : List (Posting P)) (ks : List (Debt P)) :
    sum (fun k => charge k (v::vs)) ks =
      sum (part v.target v.row.amount) ks + sum (fun k => charge k vs) ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [sum,ih,sum,sum,charge,part]
    omega

theorem splitDay (d : Nat) (vs : List (Posting P)) (ks : List (Debt P))
    (ok : ∀ v ∈ vs, sum (part v.target v.row.amount) ks = v.row.amount) :
    sum (fun k => charge k (through d vs)) ks = BatchSetoffDates.applied d (actual vs) := by
  induction vs with
  | nil =>
    simp only [through,actual,List.map_nil,BatchSetoffDates.applied]
    clear ok
    induction ks <;> simp_all [sum,charge]
  | cons v vs ih =>
    simp only [actual,List.map_cons,BatchSetoffDates.applied,through]
    split
    · rw [add,ok v (by simp),ih (fun u h => ok u (List.Mem.tail _ h))]
      rfl
    · clear ok ih
      induction ks <;> simp_all [sum,charge]

theorem totalAt (d : Nat) (vs : List (Posting P)) :
    sum (fun k => charge k (through d vs)) (keys vs) = BatchSetoffDates.applied d (actual vs) := by
  apply splitDay
  intro v mem
  rw [(once _ _ _).1,if_pos (List.mem_map_of_mem _ mem)]

end Obligations.Audit.BatchCounterTotals
