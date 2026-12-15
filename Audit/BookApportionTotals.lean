import Audit.BookApportionMatrix
namespace Obligations.Audit.BookApportion
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookIndemnity

variable (p : String) (f : Allocation) (c : Amounts) (ks : List String)
def used (p : String) (xs : Book) (m : Matrix) : Amounts := fun j => total p (column m j) xs

theorem interchange (xs : Book) (m : Matrix) :
    sum (used p xs m) ks = total p (fun r => sum (m r.key) ks) xs := by
  induction xs with
  | nil => induction ks <;> simp_all [sum,used,total]
  | cons x xs ih =>
    rw [total,← ih]
    clear ih
    induction ks with
    | nil => simp [sum]
    | cons k ks ih =>
      rw [sum,sum,sum,ih]
      simp only [used,column,total]
      split <;> omega

theorem total_exact (xs : Book) (m : Matrix) (h : fits p f c ks xs m) :
    sum (used p xs m) ks = total p (atKey f) xs := by
  rw [interchange]
  have row := h.1
  clear h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total,total,row x (.head _),ih (fun y mem => row y (.tail _ mem))]
    by_cases e : x.body.pool = p <;> simp [draw,atKey,e]

theorem criterion (xs : Book) (sep : Separate xs) (h : distinct ks) :
    (∃ m, fits p f c ks xs m) ↔ total p (atKey f) xs ≤ sum c ks := by
  constructor
  · rintro ⟨m,ok⟩
    have e := delta ks (used p xs m) c ok.2
    rw [total_exact _ _ _ _ _ _ ok] at e
    omega
  exact fun cap => ⟨_,construct p f c ks xs sep h cap⟩

theorem part (v : Amounts) (j : String) (mem : j ∈ ks) : v j ≤ sum v ks := by
  induction ks with
  | nil => cases mem
  | cons k ks ih =>
    rw [sum]
    cases mem with
    | head => omega
    | tail _ m => have := ih m; omega

theorem exhausted (xs : Book) (m : Matrix) (h : fits p f c ks xs m)
    (full : total p (atKey f) xs = sum c ks) (j : String) (mem : j ∈ ks) :
    used p xs m j = c j := by
  have e := delta ks (used p xs m) c h.2
  rw [total_exact _ _ _ _ _ _ h] at e
  have le := part ks (fun k => c k - used p xs m k) j mem
  have b : used p xs m j ≤ c j := h.2 _ mem
  dsimp only at le
  omega

end Obligations.Audit.BookApportion
