import CompareLaw

namespace After
open Ledger Ledger.Allocation B5.GuardCases
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 32768

theorem wrote (c e p : Nat) (h : 5 ≤ c → p + (if e = 5 then 8 else 0) ≤ 10) (r : Row) :
    Has (Whole.deposit c e p) r ↔ r = B5.repay c e p := by
  have single : Has (Whole.deposit c e p) r ↔ reserve c e p r = true := by
    simp [Has,Whole.deposit]
  rw [single]
  rcases r with _|⟨a,_|⟨b,_|⟨d,_|⟨j,_|⟨k,_|⟨_,_⟩⟩⟩⟩⟩⟩
  all_goals try simp [reserve,B5.repay]
  simpa [reserve,B5.repay] using (reserveExact c e p a b d j k).trans (and_iff_right h)

theorem day159 (c e p : Nat) (hc : 3 ≤ c ∧ c ≤ 5) (he : e = 5 ∨ e = 6) (r : Row) :
    Branch.Entries (factsP159 ⟨c,0,5,0,0⟩ e p askP159) r ↔ r = B5.repay c e p := by
  simp only [Branch.Entries,factsP159,openCase,singleton_iff]
  have cd : c = 3 ∨ c = 4 ∨ c = 5 := by omega
  rcases cd with k|k|k <;> subst c <;> rcases he with g|g <;> subst e <;> try rfl
  all_goals simp [solution,completeLine,due,least,holds,put,left,mark,live,atMost,
    witness,B5.repay,bit,Obligations.Audit.Trial272.bit] <;>
    congr 2 <;> omega

theorem agree159 (c e p : Nat) (hc : 3 ≤ c ∧ c ≤ 5) (he : e = 5 ∨ e = 6)
    (hp : 5 ≤ c → p + (if e = 5 then 8 else 0) ≤ 10) :
    Agrees (expanded159 [1,c,0,5,0,0,e,p]) (Whole.deposit c e p) := by
  have shape : expanded159 [1,c,0,5,0,0,e,p] =
      factsP159 ⟨c,0,5,0,0⟩ e p askP159 := by
    have no : (c == 5 && p + put (e == 5) 8 > 10) = false := by
      simp [put]; intro h; exact hp (by omega)
    have ok : (!between 3 c 5 || (e != 5 && e != 6)) = false := by
      simp [between];omega
    simp [expanded159,no,ok,judgeP159]
  rw [shape]
  exact law (factsP159 ⟨c,0,5,0,0⟩ e p askP159) rfl _ (Whole.deposit_regular c e p hp)
    (fun r => (day159 c e p hc he r).trans (wrote c e p hp r).symm)
    (fun r _ n => scalar 1 r n)

theorem aligned159 :
    answer (expanded159 [1,4,0,5,0,0,5,1]) [[0,2,0,8,1]] = some (readOne 2) ∧
    accepts (expanded159 [1,4,0,5,0,0,5,1]) [[0,1,1,8,1]] = false ∧
    answer (expanded159 [1,5,0,5,0,0,5,1]) [[0,1,1,8,1]] = some (readOne 1) ∧
    admissible (expanded159 [1,5,0,5,0,0,5,3]) = false :=
  ⟨rfl,rfl,rfl,rfl⟩

end After
