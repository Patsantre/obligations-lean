import Audit.CreditMoneyReplay

namespace Obligations.Audit.CreditMoneyChanges
open JournalDelta PortionPartitionConsistency CoverageMultiplicity
open Subsidiary (Portion)

structure State where
  face : Nat
  ended : List Portion

def free (x : State) (u : Nat) := decide (u < x.face) && !hit x.ended u

def amount (x : State) := x.face - net x.face x.ended

theorem count (x : State) (n : Nat) (ok : x.face ≤ n) :
    tally n (free x) = amount x := by
  have eq (m : Nat) : tally m (fun u => !hit x.ended u) + net m x.ended = m := by
    simp only [net,covered_exact,Nat.sub_zero,tally,hit]
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [unitSum,Nat.zero_add,ih]
      cases x.ended.any (·.has m) <;> simp only [Bool.and_true,Bool.and_false,Bool.not_false,Bool.not_true,if_true,Bool.false_eq_true,if_false] <;> omega
  have same (m : Nat) (le : m ≤ x.face) :
      tally m (free x) = tally m (fun u => !hit x.ended u) := by
    unfold tally
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [unitSum,unitSum,ih (by omega),Nat.zero_add]
      have h : m < x.face := le
      simp [free,h]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ok
  clear ok
  induction k with
  | zero =>
    unfold amount
    rw [Nat.add_zero,same _ (Nat.le_refl _)]
    have h := eq x.face
    omega
  | succ k ih =>
    have le := Nat.le_add_right x.face k
    unfold tally at ih ⊢
    rw [Nat.add_succ,unitSum,ih]
    simp [free,Nat.not_lt.mpr le]

structure Change where
  extended : Nat
  restored : Nat
  shortened : Nat
  offset : Nat
  other : Nat
  deriving DecidableEq, Repr

def Change.rise (d : Change) := d.extended + d.restored
def Change.fall (d : Change) := d.shortened + d.offset + d.other

def diff (x y : State) (posted : List Portion) : Change :=
  let n := max x.face y.face
  let gain := fun u => free y u && !free x u
  let loss := fun u => free x u && !free y u
  ⟨tally n (fun u => gain u && decide (x.face ≤ u)),
   tally n (fun u => gain u && decide (u < x.face)),
   tally n (fun u => loss u && decide (y.face ≤ u)),
   tally n (fun u => loss u && decide (u < y.face) && hit posted u),
   tally n (fun u => loss u && decide (u < y.face) && !hit posted u)⟩

private theorem split (n : Nat) (p q : Nat → Bool) :
    tally n (fun u => p u && q u) + tally n (fun u => p u && !q u) = tally n p := by
  unfold tally
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unitSum,Nat.zero_add] at ih ⊢
    cases p n <;> cases q n <;> simp only [Bool.and_true,Bool.and_false,Bool.not_false,Bool.not_true,if_true,Bool.false_eq_true,if_false] <;> omega

private theorem bound (n k : Nat) (p : Nat → Bool) :
    tally n (fun u => p u && decide (k ≤ u)) + tally n (fun u => p u && decide (u < k)) =
      tally n p := by
  simpa [← decide_not,Nat.not_le] using split n p (fun u => decide (k ≤ u))

theorem balance (x y : State) (ps : List Portion) :
    amount y + (diff x y ps).fall = amount x + (diff x y ps).rise := by
  let n := max x.face y.face
  rw [← count x n (Nat.le_max_left ..),← count y n (Nat.le_max_right ..)]
  simp only [Change.fall,Change.rise,diff,Nat.add_assoc (tally n _) (tally n _) (tally n _)]
  rw [split,bound,bound]
  have a := split n (free x) (free y)
  have b := split n (free y) (free x)
  rw [show (fun u => free y u && free x u) = (fun u => free x u && free y u) from
    funext fun _ => Bool.and_comm ..] at b
  simp only [n] at a b ⊢
  omega

end Obligations.Audit.CreditMoneyChanges
