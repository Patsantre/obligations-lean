import Audit.BookRecordingTests
import Obligations.AssignmentSettlement
namespace Obligations.Audit.BookRemit
open ClaimTransfer
variable {K P : Type}
open Bargain

theorem mono (a b d : Nat) (p : 0 < d) (h : a ≤ b) : a/d ≤ b/d := by
  apply (Nat.le_div_iff_mul_le p).mpr
  exact Nat.le_trans ((Nat.le_div_iff_mul_le p).mp (Nat.le_refl _)) h

theorem share (r : CollectionRule) (n : Nat) :
    r.share n ≤ r.share (n+1) ∧ r.share (n+1) ≤ r.share n + 1 := by
  cases r with
  | fraction a d p h =>
    simp only [CollectionRule.share,Nat.add_mul,Nat.one_mul]
    constructor
    · exact mono _ _ _ p (by omega)
    change _ ≤ (n*a/d).succ
    rw [← Nat.add_div_right _ p]
    exact mono _ _ _ p (by omega)
  | _ => simp [CollectionRule.share] <;> omega

theorem step (l : AtOld) (r : CollectionRule) (n : Nat) :
    l.owed r n ≤ l.owed r (n+1) ∧ l.owed r (n+1) ≤ l.owed r n + 1 := by
  have := share r (l.credited+l.handedFromCredited+n)
  unfold AtOld.owed
  rw [← Nat.add_assoc]
  omega

theorem interval (l : AtOld) (r : CollectionRule) (m x : Nat) :
    (∃ n, n ≤ m ∧ l.owed r n = x) ↔ l.owed r 0 ≤ x ∧ x ≤ l.owed r m := by
  induction m generalizing x with
  | zero => simp; omega
  | succ m ih =>
    have h := step l r m
    have low := (ih _).mp (show ∃ n, n ≤ m ∧ l.owed r n = l.owed r m from ⟨m,Nat.le_refl _,rfl⟩)
    constructor
    · rintro ⟨n,u,e⟩
      by_cases last : n = m+1
      · subst n; omega
      have := (ih x).mp ⟨n,by omega,e⟩
      omega
    intro z
    by_cases last : l.owed r (m+1) = x
    · exact ⟨_,Nat.le_refl _,last⟩
    obtain ⟨n,u,e⟩ := (ih x).mpr (by omega)
    exact ⟨n,by omega,e⟩

end Obligations.Audit.BookRemit
