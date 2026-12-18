import Wide
import Narrow

/-! Границы независимы от названий тестов. Проверяется действие
двух форм на остатках и на неполных сведениях. -/
namespace Ledger.Bounds
open Narrow
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem usable168 (a b p c d e f h : Nat) (hp : p ≤ 100)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (he : e ≤ 2) (hf : f ≤ 2) (hh : h ≤ 2) :
    portionFile a b p c d e f h = portions a b p c d e f h askP168 := by
  simp [portionFile,show ¬a > 1 by omega,show ¬b > 1 by omega,show ¬c > 1 by omega,
    show ¬d > 1 by omega,show ¬p > 100 by omega,show ¬e > 2 by omega,
    show ¬f > 2 by omega,show ¬h > 2 by omega]

theorem amount168 (a b p c d e f h : Nat) (full : 70 ≤ p ∨ c ≠ 1) (unpaid : p < 100) :
    byFacts (portions a b p c d e f h askP168) = .value (.pair 6 (100-p)) := by
  let request := if on c then 30 else 100-p
  have ok : before request (100-p) = false := by
    simp [request,on,before]
    split <;> omega
  have cap : 100-p ≤ request := by
    simp [request,put,on]
    split <;> omega
  have positive : decide (100-p>0) = true := decide_eq_true (by omega)
  simp only [portions,ok,Bool.false_and,Bool.or_self,positive,put,Bool.false_eq_true,if_false]
  change View.value (.pair 6 (min (100-p) request)) = _
  rw [Nat.min_eq_left cap]

theorem partial168 (p b : Nat) (short : p < 70) :
    byFacts (portions 0 b p 1 0 0 0 0 askP168) = .unknown ∧
    accepts (portions 0 b p 1 0 0 0 0 askP168) [[2,0,0,0,p]] = true := by
  have h1 : before 30 (100-p) = true := decide_eq_true (by omega)
  have h2 : decide (100-p>0) = true := decide_eq_true (by omega)
  simp only [portions,show on 1 = true from rfl,if_true,h1,h2]
  constructor
  · simp [off,on,put,openCase,byFacts,image,Menu.all,rule,common]
    <;> rfl
  · simp [off,on,put,accepts,openCase,criterion,Exact,Allocation.singleton_iff]
    have eq : solution [mark (2+bit false), due false 3, least 0 (100-p), balance 0 2, mark p] = [2,0,0,0,p] := by
      change [2,0,min 0 (100-p),0-min 0 (100-p),p] = _
      simp
    simp [eq]

theorem evidence168 (p : Nat) (short : p < 70) :
    let consume := fun consent split hard title =>
      byFacts (portions 0 consent p 1 0 split hard title askP168)
    consume 0 2 0 0 = .unknown ∧ consume 0 2 2 0 = .unknown ∧
    consume 1 2 0 0 = .value (.pair 6 30) ∧
    consume 0 2 2 1 = .value (.pair 3 (100-p)) ∧
    consume 0 2 2 2 = .value (.pair 6 30) := by
  have h1 : before 30 (100-p) = true := decide_eq_true (by omega)
  have h2 : decide (100-p>0) = true := decide_eq_true (by omega)
  simp only [portions,show on 1 = true from rfl,if_true,h1,h2]
  have h : min (100-p) 30 = 30 := Nat.min_eq_right (by omega)
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change View.value (.pair 6 (min (100-p) 30)) = _; rw [h]
  · change View.value (.pair 3 (min (100-p) (100-p))) = _; simp
  · change View.value (.pair 6 (min (100-p) 30)) = _; rw [h]

theorem special168 :
    let s := [[1,6,30,1,69]]
    let receive := fun consent =>
      answer (expanded168 [1,5,0,5,0,0,0,consent,69,1,0,2,2,2]) s
    receive 0 = some (.value (.pair 6 30)) ∧ receive 1 = some (.value (.pair 6 30)) ∧
    answer (expanded168 [1,5,0,5,0,0,0,0,69,1,0]) [[2,0,0,0,69]] = some .unknown ∧
    answer (expanded168 [1,5,0,5,0,0,0,0,70,1,1]) [[1,6,30,0,70]] =
      some (.value (.pair 6 30)) ∧
    answer (expanded168 [1,5,0,5,0,0,0,0,100,1,1]) [[0,3,0,0,100]] =
      some (.value (.pair 3 0)) := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem full_composition (f b : Bool) :
    (parties (bit f) (bit b)).contains .customer = true ∧
    (parties (bit f) (bit b)).contains .builder = true ∧
    (parties (bit f) (bit b)).contains .fund = b := by
  cases f <;> cases b <;> exact ⟨rfl,rfl,rfl⟩

theorem after260 (c k : Nat) (form fund : Bool)
    (cut : 12 ≤ c) (endday : c ≤ 40) (seen : c ≤ k) (report : 15 ≤ k) :
    let result := fun r => byFacts (consolidation ⟨c,0,k,0,0⟩ (bit form) (bit fund) r askP260)
    result 0 = readOne 100000 ∧ result 1 = readOne (if fund then 0 else 75000) ∧
    result 2 = .unknown := by
  let t := Time.mk c 0 k 0 0
  have h1 : live t 12 = true := decide_eq_true cut
  have h2 : visible t 15 = true := decide_eq_true report
  have h3 : visible t c = true := decide_eq_true seen
  change byFacts (consolidation t _ _ _ _) = _ ∧ byFacts (consolidation t _ _ _ _) = _ ∧ byFacts (consolidation t _ _ _ _) = _
  have h4 : decide (t.cut < 10) = false := by simp [t];omega
  have h5 : decide (t.cut > 40) = false := by simp [t];omega
  have h6 : visible t t.cut = true := h3
  simp only [consolidation,h1,h2,h4,h5,h6]
  cases form <;> cases fund <;> exact ⟨rfl,rfl,rfl⟩

theorem limits260 :
    let u := fun c k b => byFacts (expanded260 [1,c,0,k,0,0,1,b,1])
    u 11 15 1 = readOne 100000 ∧ u 12 14 1 = .unknown ∧
    u 12 15 0 = readOne 75000 ∧ u 12 15 1 = readOne 0 ∧
    admissible (expanded260 [1,12,0,11,0,0,1,1,1]) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Ledger.Bounds
