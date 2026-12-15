import Audit.BookDischargePrefix
namespace Obligations.Audit.BookDischarge
open Surety Surety.Deadline Surety.Change
variable {K P : Type} [DecidableEq K] [DecidableEq P]

def earliest (n : Nat) : List Line → Nat
  | [] => 0
  | r :: rs => max (search r n) (earliest n rs)

def agrees (rs : List Line) (k : Nat) := ∀ r ∈ rs, quantity r k = r.expected

theorem earliest_le (n : Nat) (rs : List Line) (k : Nat) :
    earliest n rs ≤ k ↔ ∀ r ∈ rs, search r n ≤ k := by
  induction rs with
  | nil => simp [earliest]
  | cons r rs ih => simp [earliest,Nat.max_le,List.mem_cons,ih]

theorem common (n : Nat) (rs : List Line) :
    (∃ k, k ≤ n ∧ agrees rs k) ↔ agrees rs (earliest n rs) := by
  constructor
  · rintro ⟨k,h,a⟩
    have e (r : Line) (m : r ∈ rs) := first r n
      (show r.expected ≤ quantity r n by rw [← a r m]; exact monotone r k n h)
    have le := (earliest_le n rs k).mpr (fun r m => (e r m).2 k (Nat.le_of_eq (a r m).symm))
    intro r m
    exact Nat.le_antisymm (Nat.le_trans (monotone r _ _ le) (Nat.le_of_eq (a r m)))
      (Nat.le_trans (e r m).1 (monotone r _ _
        ((earliest_le _ _ _).mp (Nat.le_refl (earliest n rs)) r m)))
  exact fun h => ⟨_,(earliest_le n rs n).mpr (fun r _ => bounded r n),h⟩

theorem interval (rs : List Line) {i j k : Nat} (a : agrees rs i) (b : agrees rs k)
    (lo : i ≤ j) (hi : j ≤ k) : agrees rs j := by
  intro r m
  exact Nat.le_antisymm (Nat.le_trans (monotone r j k hi) (Nat.le_of_eq (b r m)))
    (Nat.le_trans (Nat.le_of_eq (a r m).symm) (monotone r i j lo))

def together (n : Nat) (rs : List Line) : Bool :=
  let k := earliest n rs
  rs.all fun r => quantity r k == r.expected

theorem pairwise (n : Nat) (rs : List Line) :
    together n rs = true ↔ ∀ r ∈ rs, ∀ s ∈ rs,
      ∃ k, k ≤ n ∧ quantity r k = r.expected ∧ quantity s k = s.expected := by
  have eq : together n rs = true ↔ agrees rs (earliest n rs) := by
    simp [together,agrees,List.all_eq_true]
  rw [eq]
  constructor
  · intro h r m s u
    exact ⟨_,(earliest_le n rs n).mpr (fun t _ => bounded t n), h r m,h s u⟩
  intro h r m
  have hi (s : Line) (u : s ∈ rs) : s.expected ≤ quantity s n := by
    obtain ⟨k,l,_,q⟩ := h r m s u
    exact Nat.le_trans (Nat.le_of_eq q.symm) (monotone s k n l)
  have covers (s : Line) (u : s ∈ rs) :=
    (earliest_le n rs _).mp (Nat.le_refl _) s u
  apply Nat.le_antisymm
  · have limit : ∀ l : List Line, (∀ s ∈ l, s ∈ rs) → quantity r (earliest n l) ≤ r.expected := by
      intro l
      induction l with
      | nil =>
        intro _
        obtain ⟨k,_,e,_⟩ := h r m r m
        exact Nat.le_trans (monotone r 0 k (Nat.zero_le _)) (Nat.le_of_eq e)
      | cons s l ih =>
        intro sub
        have u := sub s (by simp)
        obtain ⟨k,_,q,e⟩ := h r m s u
        rw [earliest]
        by_cases le : earliest n l ≤ search s n
        · rw [Nat.max_eq_left le]
          exact Nat.le_trans (monotone r _ k ((first s n (hi s u)).2 k (Nat.le_of_eq e.symm))) (Nat.le_of_eq q)
        rw [Nat.max_eq_right (by omega)]
        exact ih (fun t ht => sub t (by simp [ht]))
    exact limit rs (fun _ x => x)
  exact Nat.le_trans (first r n (hi r m)).1 (monotone r _ _ (covers r m))

end Obligations.Audit.BookDischarge
