import Audit.BookRecoursePayment
namespace Obligations.Audit.BookRecourse
open IndependentGuarantee IndependentGuarantee.Cover
variable {K P : Type}

variable (proper : Share)
def lower : List Line → Nat
  | [] => 0
  | x::xs => max (least proper x) (lower xs)

def explains (xs : List Line) (n : Nat) := ∀ x ∈ xs, covered proper n x = x.expected

theorem lower_bound (xs : List Line) (n : Nat) :
    lower proper xs ≤ n ↔ ∀ x ∈ xs, least proper x ≤ n := by
  induction xs with
  | nil => simp [lower]
  | cons x xs ih => simp [lower,Nat.max_le,ih]

theorem all_rows (xs : List Line) (n : Nat) :
    explains proper xs n ↔
      lower proper xs ≤ n ∧ ∀ x ∈ xs, valid proper x ∧ allows proper x n := by
  rw [lower_bound]
  constructor
  · intro h
    exact ⟨fun x m => ((row ..).mp (h x m)).2.1,
      fun x m => ⟨((row ..).mp (h x m)).1,((row ..).mp (h x m)).2.2⟩⟩
  rintro ⟨l,u⟩ x m
  exact (row ..).mpr ⟨(u x m).1,l x m,(u x m).2⟩

theorem down (xs : List Line) (a b : Nat) (h : explains proper xs b)
    (l : lower proper xs ≤ a) (u : a ≤ b) : explains proper xs a := by
  rw [all_rows] at h ⊢
  exact ⟨l,fun x m => ⟨(h.2 x m).1,fun tight => Nat.le_trans u ((h.2 x m).2 tight)⟩⟩

def check (xs : List Line) (n : Nat) :=
  xs.all fun x => covered proper n x == x.expected

theorem check_iff (xs : List Line) (n : Nat) :
    check proper xs n = true ↔ explains proper xs n := by
  simp [check,explains,List.all_eq_true]

theorem compatible (xs : List Line) :
    check proper xs (lower proper xs) = true ↔ ∃ n, explains proper xs n := by
  rw [check_iff]
  constructor
  · exact fun h => ⟨_,h⟩
  rintro ⟨n,h⟩
  exact down proper xs _ n h (Nat.le_refl _) ((all_rows ..).mp h).1

theorem unique (xs : List Line) :
    (check proper xs (lower proper xs) = true ∧ check proper xs (lower proper xs + 1) = false) ↔
      ∃ n, explains proper xs n ∧ ∀ m, explains proper xs m → m = n := by
  rw [check_iff,← Bool.not_eq_true,check_iff]
  constructor
  · rintro ⟨h,u⟩
    refine ⟨_,h,fun m hm => ?_⟩
    have bound := ((all_rows ..).mp hm).1
    by_cases eq : m = lower proper xs
    · exact eq
    exact False.elim (u (down proper xs _ m hm (by omega) (by omega)))
  rintro ⟨n,h,u⟩
  have lo := down proper xs _ n h (Nat.le_refl _) ((all_rows ..).mp h).1
  refine ⟨lo,fun hi => ?_⟩
  have a := u _ lo
  have b := u _ hi
  omega

end Obligations.Audit.BookRecourse
