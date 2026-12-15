import Audit.BatchSetoffBook
import Audit.CoverageMultiplicity

namespace Obligations.Audit.BatchCounterBands
open BatchPayments BatchSetoffTrace Setoff BatchSetoffBands
open CoverageMultiplicity
open Subsidiary (Portion)
variable {P : Type} [DecidableEq P]

structure Posting (P : Type) where
  target : Debt P
  row : Block

def slices (k : Debt P) : List (Posting P) → List Portion
  | [] => []
  | v::vs => if v.target = k then v.row.entries.map Match.activePart ++ slices k vs
             else slices k vs

def charge (k : Debt P) : List (Posting P) → Nat
  | [] => 0
  | v::vs => (if v.target = k then v.row.amount else 0) + charge k vs

def apart (p q : Portion) : Bool := p.hi ≤ q.lo || q.hi ≤ p.lo

def check (n : Nat) : List Portion → Bool
  | [] => true
  | p::ps => decide (p.hi ≤ n) && ps.all (apart p) && check n ps

theorem absent (p : Portion) (ps : List Portion) (u : Nat) (here : p.has u = true)
    (disjoint : ps.all (apart p) = true) : hits ps u = 0 := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at disjoint
    have away := disjoint.1
    have miss : q.has u = false := by
      simp [apart,Portion.has] at here away ⊢
      omega
    simpa [hits,List.filter,miss] using ih disjoint.2

theorem atMostOnce (n : Nat) (ps : List Portion) (ok : check n ps = true) :
    ∀ u, hits ps u ≤ 1 := by
  intro u
  induction ps with
  | nil => exact (by decide : 0 ≤ 1)
  | cons p ps ih =>
    simp only [check,Bool.and_eq_true] at ok
    cases h : p.has u with
    | false => simpa [hits,List.filter,h] using ih ok.2
    | true =>
      have zero := absent p ps u h ok.1.2
      simp [hits,List.filter,h] at zero ⊢
      exact zero

private theorem unitsBound (ps : List Portion) (n : Nat)
    (one : ∀ u, hits ps u ≤ 1) : gross n ps ≤ n := by
  rw [gross_units]
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [PortionPartitionConsistency.unitSum,Nat.zero_add]
    exact Nat.add_le_add ih (one n)

def names (vs : List (Posting P)) :=
  ∀ v ∈ vs, ∀ m ∈ v.row.entries, m.declaration = v.row.id

private theorem appendGross (id : String) (ms : List Match) (ps : List Portion) (n : Nat)
    (same : ∀ m ∈ ms, m.declaration = id)
    (ok : check n (ms.map Match.activePart ++ ps) = true) :
    gross n (ms.map Match.activePart ++ ps) = units id ms + gross n ps ∧ check n ps = true := by
  induction ms with
  | nil => exact ⟨(Nat.zero_add _).symm,ok⟩
  | cons m ms ih =>
    simp only [List.map,List.cons_append,check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rest,tail⟩ := ih (fun x mem => same x (List.mem_cons_of_mem _ mem)) ok.2
    refine ⟨?_,tail⟩
    rw [List.map,List.cons_append,gross,Nat.min_eq_right ok.1.1,rest,
      cons_units id m ms (same _ (List.mem_cons_self ..))]
    simp only [Match.activePart]
    omega

theorem exactCharge (k : Debt P) (vs : List (Posting P)) (n : Nat)
    (tag : names vs) (ok : check n (slices k vs) = true) :
    charge k vs = gross n (slices k vs) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have tail : names vs := fun x mem => tag x (List.mem_cons_of_mem _ mem)
    by_cases h : v.target = k
    · simp only [slices,charge,h,if_true] at ok ⊢
      obtain ⟨total,next⟩ := appendGross _ _ _ _ (tag v (List.mem_cons_self ..)) ok
      rw [total,ih tail next]
      rfl
    · simp only [slices,charge,h,if_false,Nat.zero_add] at ok ⊢
      exact ih tail ok

theorem balance (k : Debt P) (vs : List (Posting P)) (n : Nat)
    (tag : names vs) (ok : check n (slices k vs) = true) :
    (∀ u, hits (slices k vs) u ≤ 1) ∧ charge k vs = net n (slices k vs) ∧ charge k vs ≤ n := by
  have one := atMostOnce _ _ ok
  rw [exactCharge k vs n tag ok]
  exact ⟨one,(once_iff ..).mp (fun u _ => one u),unitsBound _ _ one⟩

end Obligations.Audit.BatchCounterBands
