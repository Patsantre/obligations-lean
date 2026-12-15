import Audit.BookPactRegisterDecision
namespace Obligations.Audit.BookPactRegister
open BookRanks
abbrev Stream := List (String × Nat)

def sumBy (test : String → Bool) : Stream → Nat
  | [] => 0
  | (who,n) :: rest => (if test who then n else 0) + sumBy test rest

def volume := sumBy (fun _ => true)
def paid (who : String) := sumBy (fun k => k == who)

theorem split (xs : Stream) (test : String → Bool) (who : String) :
    sumBy test xs = (if test who then paid who xs else 0) +
      sumBy (fun k => test k && !(k == who)) xs := by
  unfold paid
  induction xs with
  | nil => simp [sumBy]
  | cons e xs ih =>
    obtain ⟨a,n⟩ := e
    simp only [sumBy,ih]
    by_cases h : a = who
    · subst a
      by_cases t : test who = true <;> simp [t] <;> omega
    have ne : (a == who) = false := Bool.eq_false_iff.mpr (mt (beq_iff_eq ..).mp h)
    simp [ne] <;> omega

theorem dominates (xs ys : Stream) (h : ∀ who, paid who xs ≤ paid who ys) :
    volume xs ≤ volume ys := by
  have restrict (keys : List String) (test : String → Bool)
      (cover : ∀ w, test w = true → 0 < paid w xs → w ∈ keys) :
      sumBy test xs ≤ sumBy test ys := by
    induction keys generalizing test with
    | nil =>
      have none (w : String) (m : test w = true) : paid w xs = 0 :=
        Nat.eq_zero_of_not_pos fun pos => List.not_mem_nil _ (cover w m pos)
      have zero (zs : Stream) (z : ∀ w, test w = true → paid w zs = 0) : sumBy test zs = 0 := by
        induction zs with
        | nil => rfl
        | cons e zs ih =>
          obtain ⟨a,n⟩ := e
          simp only [paid,sumBy] at z
          rw [sumBy,ih (fun w t => (by have e := z w t;unfold paid;omega))]
          cases t : test a with
          | false => rfl
          | true =>
            have eq := z a t
            simp at eq
            simp;omega
      rw [zero xs none]
      exact Nat.zero_le _
    | cons k keys ih =>
      rw [split xs test k,split ys test k]
      apply Nat.add_le_add
      · cases test k <;> simp [h]
      apply ih
      intro w active pos
      obtain ⟨m,ne⟩ := Bool.and_eq_true _ _ |>.mp active
      rcases List.mem_cons.mp (cover w m pos) with rfl|mem
      · simp at ne
      exact mem
  apply restrict (xs.map Prod.fst) (fun _ => true)
  intro w _ pos
  clear restrict h
  induction xs with
  | nil => cases pos
  | cons e xs ih =>
    obtain ⟨a,n⟩ := e
    by_cases eq : a = w
    · simp [eq]
    have lt : 0 < paid w xs := by simpa [paid,sumBy,eq] using pos
    exact List.mem_cons_of_mem _ (ih lt)

def reserves (banks : List Bank) : Stream := banks.map fun b => (b.holder,pending b.row)

theorem capacity (banks : List Bank) (who : String) :
    volume (reserves banks) = total pending (banks.map Entry.row) ∧
    paid who (reserves banks) = total pending ((banks.filter fun b => b.holder == who).map Entry.row) := by
  induction banks with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    unfold volume paid reserves at *
    cases e : b.holder == who <;>
      simp [sumBy,List.filter_cons,e,total] at * <;> simp [ih]

theorem fits (v : Version) (xs : Stream) (h : ∀ who, paid who xs ≤ (line v who).left) :
    volume xs ≤ (totalsOf v).pending := by
  have eq : volume (reserves (pact v).junior) = (totalsOf v).pending := (capacity _ "").1
  rw [← eq]
  exact dominates _ _ fun w => by rw [(capacity _ w).2];exact h w

end Obligations.Audit.BookPactRegister
