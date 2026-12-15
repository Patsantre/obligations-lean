import Audit.BookBridgeLimit
namespace Obligations.Audit.BookBridge
open IndependentGuarantee.Cover BookRecourse BookBeneficiary

variable (p : Share) (xs : List Line) (c : Case)

def curve (n : Nat) :=
  (rangeAt c.paid c.loss c.history n).any fun i => decide (i.1 ≤ c.burden ∧ c.burden ≤ i.2)

theorem curve_iff' (n : Nat) :
    curve c n = true ↔ n ≤ c.paid ∧ (∀ r ∈ c.history, r.reimbursed ≤ c.paid) ∧
      ∃ f, consistent c.paid c.loss c.history f ∧ f n = c.burden := by
  rw [← range_iff]
  unfold curve
  cases rangeAt c.paid c.loss c.history n <;> simp [Option.any]

def through : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1)::through n

theorem mem (m n : Nat) : n ∈ through m ↔ n ≤ m := by
  induction m with
  | zero => simp [through]
  | succ m ih => rw [through,List.mem_cons,ih]; omega

def amounts := (through c.paid).filter fun n =>
  budget p xs c n && c.history.all (fun r => decide (r.reimbursed ≤ n)) && curve c n

def possibleAt (n : Nat) :=
  ∃ k f, funded p xs c n k ∧ n ≤ c.paid ∧ (∀ r ∈ c.history, r.reimbursed ≤ n) ∧
    consistent c.paid c.loss c.history f ∧ f n = c.burden

theorem exact (n : Nat) : n ∈ amounts p xs c ↔ possibleAt p xs c n := by
  simp only [amounts,List.mem_filter,mem,Bool.and_eq_true,budget_iff,
    List.all_eq_true,decide_eq_true_eq,curve_iff']
  constructor
  · rintro ⟨_,⟨⟨k,h⟩,a⟩,b,_,f,z⟩
    exact ⟨k,f,h,b,a,z⟩
  rintro ⟨k,f,h,b,a,z⟩
  exact ⟨by omega,⟨⟨k,h⟩,a⟩,b,fun r m => Nat.le_trans (a r m) b,f,z⟩

theorem no_solution : amounts p xs c = [] ↔ ¬ ∃ n, possibleAt p xs c n := by
  simp only [← exact]
  cases amounts p xs c with
  | nil => simp
  | cons x ys => exact iff_of_false (by simp) (fun h => h ⟨x,by simp⟩)

end Obligations.Audit.BookBridge
