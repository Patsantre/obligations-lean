import Audit.BookApportionLevels
namespace Obligations.Audit.BookApportion
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookIndemnity

variable (p : String) (f : Allocation) (c : Amounts) (ks : List String)

def draw (r : Line) := if r.body.pool = p then f r.key else 0

def distribute : Book → Matrix
  | [] => fun _ _ => 0
  | r::rs => fun id j =>
    if id = r.key then
      level c (total p (atKey f) (r::rs)) ks j - level c (total p (atKey f) rs) ks j
    else distribute rs id j

def column (m : Matrix) (j : String) := fun r : Line => m r.key j

def fits (xs : Book) (m : Matrix) :=
  (∀ r ∈ xs, sum (m r.key) ks = draw p f r) ∧
  ∀ j ∈ ks, total p (column m j) xs ≤ c j

theorem rows (xs : Book) (sep : Separate xs) (h : distinct ks)
    (cap : total p (atKey f) xs ≤ sum c ks) (r : Line) (mem : r ∈ xs) :
    sum (distribute p f c ks xs r.key) ks = draw p f r := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    have e : total p (atKey f) (x::xs) = draw p f x + total p (atKey f) xs := rfl
    have le : total p (atKey f) xs ≤ total p (atKey f) (x::xs) := by omega
    cases mem with
    | head =>
      have d := delta ks _ _ (fun j _ => growing c ks j _ _ le)
      rw [filled _ _ h,filled _ _ h] at d
      simp only [distribute,if_true]
      omega
    | tail _ m =>
      simp only [distribute,if_neg (sep.1 r m)]
      exact ih sep.2 (Nat.le_trans le cap) m

theorem columns (xs : Book) (sep : Separate xs) (j : String) :
    total p (column (distribute p f c ks xs) j) xs =
      level c (total p (atKey f) xs) ks j := by
  induction xs with
  | nil => simp [total,zero]
  | cons x xs ih =>
    rw [total,same_total xs p _ (column (distribute p f c ks xs) j)
      (fun y m => by simp [column,distribute,sep.1 y m]),ih sep.2]
    have e : total p (atKey f) (x::xs) = draw p f x + total p (atKey f) xs := rfl
    have le := growing c ks j (total p (atKey f) xs) (total p (atKey f) (x::xs)) (by omega)
    simp only [column,distribute,if_true]
    split
    · omega
    next ne =>
      have eq : draw p f x = 0 := if_neg ne
      rw [e,eq,Nat.zero_add,Nat.zero_add]

theorem construct (xs : Book) (sep : Separate xs) (h : distinct ks)
    (cap : total p (atKey f) xs ≤ sum c ks) :
    fits p f c ks xs (distribute p f c ks xs) :=
  ⟨rows _ _ _ _ _ sep h cap,fun j _ => by rw [columns _ _ _ _ _ sep]; exact limited ..⟩

end Obligations.Audit.BookApportion
