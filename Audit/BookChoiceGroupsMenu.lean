import Audit.BookRemedyRegisterComplete
namespace Obligations.Audit.BookChoiceGroups
open ChoiceOfPerformance BookRemedies

abbrev Pick := List Nat
/-- Номера действий от 0 до n−1. Порядок записи не имеет значения. -/
def codes : Nat → Pick → Pick
  | 0, _ => []
  | n+1, xs => if n ∈ xs then n :: codes n xs else codes n xs

theorem member (n : Nat) (xs : Pick) (i : Nat) : i ∈ codes n xs ↔ i < n ∧ i ∈ xs := by
  induction n with
  | zero => simp [codes]; omega
  | succ n ih =>
    rw [codes]
    by_cases h : n ∈ xs
    · rw [if_pos h,List.mem_cons,ih]
      by_cases e : i = n
      · subst i; simp [h]
      simp only [e,false_or]
      exact and_congr_left fun _ => by omega
    rw [if_neg h,ih]
    apply and_congr_left
    intro a
    have : i ≠ n := fun e => h (e ▸ a)
    omega

theorem same (n : Nat) (xs ys : Pick)
    (h : ∀ i, i < n → (i ∈ xs ↔ i ∈ ys)) : codes n xs = codes n ys := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [codes,codes,ih (fun i hi => h i (by omega))]
    by_cases m : n ∈ xs
    · rw [if_pos m,if_pos ((h n (by omega)).mp m)]
    rw [if_neg m,if_neg (mt (h n (by omega)).mpr m)]

theorem normal (n : Nat) (xs : Pick) : codes n (codes n xs) = codes n xs :=
  same n _ _ fun i h => (member n xs i).trans (and_iff_right h)

def distinct : Pick → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ distinct xs

theorem noRepeat (n : Nat) (xs : Pick) : distinct (codes n xs) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [codes]
    split
    · exact ⟨fun h => Nat.lt_irrefl _ ((member ..).mp h).1,ih⟩
    exact ih

def initial : Nat → Pick
  | 0 => []
  | m+1 => m :: initial m

theorem size (m : Nat) : (initial m).length = m := by
  induction m <;> simp_all [initial]

theorem below (m i : Nat) : i ∈ initial m ↔ i < m := by
  induction m with
  | zero => simp [initial]
  | succ m ih => rw [initial,List.mem_cons,ih];omega

theorem takeInitial (m n : Nat) (le : m ≤ n) : codes n (initial m) = initial m := by
  induction n generalizing m with
  | zero => have : m = 0 := by omega
            subst m; rfl
  | succ n ih =>
    rw [codes]
    by_cases h : m ≤ n
    · rw [if_neg (mt (below ..).mp (by omega)),ih m h]
    have eq : m = n+1 := by omega
    subst m
    rw [if_pos ((below ..).mpr (by omega))]
    have e : codes n (initial (n+1)) = codes n (initial n) := by
      apply same
      intro i hi
      rw [below,below]
      omega
    rw [e,ih n (by omega)]
    rfl

structure Menu where
  count : Nat
  quota : Nat
  positive : 0 < quota
  room : quota < count

def allowed (m : Menu) (xs : Pick) := xs.length = m.quota ∧ codes m.count xs = xs

theorem two (m : Menu) : ∃ x y, x ≠ y ∧ allowed m x ∧ allowed m y := by
  obtain ⟨n,k,pos,lt⟩ := m
  cases k with
  | zero => omega
  | succ k =>
    let y := (k+1) :: initial k
    refine ⟨initial (k+1),y,by simp [y,initial];omega,⟨size _,takeInitial _ _ (by exact Nat.le_of_lt lt)⟩,
      by simp [y,size],?_⟩
    change codes n y = y
    have shrink : codes n y = codes (k+2) y := by
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases eq : n = k+1
        · subst n; rfl
        have no : n ∉ y := by
          simp only [y,List.mem_cons,below]
          omega
        rw [codes,if_neg no]
        exact ih (by omega)
    have low : codes (k+1) y = codes (k+1) (initial k) := by
      apply same
      intro i hi
      simp only [y,List.mem_cons,below]
      omega
    rw [shrink,codes,if_pos (by simp [y]),low,takeInitial _ _ (by omega)]

def choices (m : Menu) (person : Holder) : Alternative Pick :=
  ⟨allowed m,two m,person⟩

instance (m : Menu) (person : Holder) : DecidablePred (choices m person).available :=
  fun x => inferInstanceAs (Decidable (x.length = m.quota ∧ codes m.count x = x))

end Obligations.Audit.BookChoiceGroups
