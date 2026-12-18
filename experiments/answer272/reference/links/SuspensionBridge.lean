import CompareLaw
namespace After
open Ledger Ledger.Allocation Ledger.Omission
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem single_order (t : Time) (p s : Nat) (late : Bool) (r : Row) :
    Licensed (moment t p s late) r ↔
    r = B5.schedule t.cut p s (Whole.bit late) := by
  unfold moment B5.schedule
  by_cases a : s < 5
  · simp only [if_pos a,singleton_iff];rfl
  by_cases b : t.cut < 41
  · simp only [if_neg a,if_pos b,singleton_iff];rfl
  simp only [if_neg a,if_neg b,singleton_iff]
  have line (n : Nat) : solution (dueAfter n) = [if 17-n = 0 then 0 else 5,17-n,0] := by
    change [min 5 (put (before n 17) 5),17-n,0] = _
    by_cases lt : n < 17
    · simp [put,before,lt,show 17-n ≠ 0 by omega]
    · simp [put,before,lt,show 17-n = 0 by omega]
  simp only [line]
  by_cases c : t.cut = 41
  · cases late <;> simp [c,Whole.bit]
  · have k : 41 < t.cut := by omega
    simp [c,k]

theorem agree144 (c p s : Nat) (hc : c ≤ 42) (hs : s = 4 ∨ s = 5) :
    Agrees (expanded144 [1,c,0,42,0,0,p,s]) (Whole.suspension c p s) := by
  let t := Time.mk c 0 42 0 0
  let g := factsP144 t p s askP144
  have eq : expanded144 [1,c,0,42,0,0,p,s] = g := by
    simp [expanded144,hc,hs,g,judgeP144,t]
  rw [eq]
  apply law g rfl _ (Whole.suspension_regular p c s)
  · intro r
    have link : Branch.Entries g r ↔ Licensed (twoOrders t p s) r := by
      have h := orders144 t p s
      simp only [factsP144,openCase,accepts] at h
      exact (collapse _ _).mpr h r
    rw [link]
    simp only [twoOrders,join_iff,single_order,Has,Whole.suspension,B5.GuardCases.pathIff]
    simp [Ledger.Interest.both_bools,t]
  · exact fun r _ n => scalar 1 r n

theorem aligned144 :
    let k := expanded144 [1,41,0,42,0,0,1,5]
    answer k [[5,16,0],[5,17,0]] = some .divided ∧
    accepts k [] = false ∧ accepts k [[5,16,0]] = false ∧
    answer (expanded144 [1,40,0,42,0,0,1,5]) [[2,0,17]] = some (readOne 0) ∧
    answer (expanded144 [1,42,0,42,0,0,1,5]) [[5,16,0]] = some (readOne 16) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩
end After
