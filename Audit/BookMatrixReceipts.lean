import Audit.BookMatrixCell
namespace Obligations.Audit.BookMatrix
open PluralObligation
variable {n m : Nat}

def debits (p : Matrix n m) : Vector n := fun i => sumMembers m (p i)
def receipts (p : Matrix n m) : Vector m := fun j => sumMembers n (fun i => p i j)
def net (x y : Vector n) : Vector n := fun i => x i - y i

variable (r : Vector n) (c : Vector m) (p : Matrix n m)
def within := (∀ i, debits p i ≤ r i) ∧ (∀ j, receipts p j ≤ c j)
def fits (left : Matrix n m) := realizes r c (fun i j => p i j + left i j)

theorem remainder (left : Matrix n m) :
    fits r c p left ↔ within r c p ∧ realizes (net r (debits p)) (net c (receipts p)) left := by
  simp only [fits,within,realizes,plus,net,debits,receipts]
  constructor
  · rintro ⟨rows,cols⟩
    change ∀ i, sumMembers m (p i) + sumMembers m (left i) = r i at rows
    exact ⟨⟨fun i => by have := rows i; omega,fun j => by have := cols j; omega⟩,
      fun i => by have := rows i; omega,fun j => by have := cols j; omega⟩
  rintro ⟨⟨a,b⟩,s,t⟩
  exact ⟨fun i => by rw [s,Nat.add_sub_of_le (a i)],fun j => by rw [t,Nat.add_sub_of_le (b j)]⟩

theorem same_remaining (eq : sumMembers n r = sumMembers m c) (ok : within r c p) :
    sumMembers n (net r (debits p)) = sumMembers m (net c (receipts p)) := by
  have a := minus r (debits p) ok.1
  have b := minus c (receipts p) ok.2
  have g : sumMembers n (debits p) = sumMembers m (receipts p) := exchange p
  unfold net
  omega

theorem posting_iff :
    (∃ left, fits r c p left) ↔ sumMembers n r = sumMembers m c ∧ within r c p := by
  constructor
  · rintro ⟨l,h⟩
    exact ⟨(feasible r c).mp ⟨_,h⟩,((remainder ..).mp h).1⟩
  rintro ⟨eq,h⟩
  exact ⟨_,(remainder ..).mpr ⟨h,built _ _ (same_remaining _ _ _ eq h)⟩⟩

theorem exposure (eq : sumMembers n r = sumMembers m c) (ok : within r c p)
    (i : Fin n) (j : Fin m) (k : Nat) :
    (∃ left, fits r c p left ∧ left i j = k) ↔
      allowed (net r (debits p)) (net c (receipts p)) i j k := by
  rw [← cell_iff _ _ _ _ (same_remaining _ _ _ eq ok)]
  simp only [remainder,ok,true_and]

theorem payment_total (left : Matrix n m) (h : fits r c p left) :
    sumMembers n (debits p) + sumMembers n (debits left) = sumMembers n r ∧
    sumMembers m (receipts p) + sumMembers m (receipts left) = sumMembers m c := by
  obtain ⟨ok,rows,cols⟩ := (remainder ..).mp h
  have a : debits left = net r (debits p) := funext rows
  have b : receipts left = net c (receipts p) := funext cols
  rw [a,b,Nat.add_comm,Nat.add_comm (sumMembers m _)]
  exact ⟨minus _ _ ok.1,minus _ _ ok.2⟩

end Obligations.Audit.BookMatrix
