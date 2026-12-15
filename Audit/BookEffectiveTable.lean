import Audit.BookJointAmountsCompute
namespace Obligations.Audit.BookEffective
open SuretyConsistency (FilingBounds)

abbrev Requests := List (FilingBounds × Nat)
def legal (d : FilingBounds) (n : Nat) : Prop :=
  min d.collectible d.lower ≤ n ∧ n ≤ min d.collectible (d.upper + d.concurrent)
instance (d : FilingBounds) (n : Nat) : Decidable (legal d n) := by
  unfold legal
  infer_instance

def assign : Requests → FilingBounds → Nat
  | [],d => min d.collectible d.lower
  | (a,n)::ts,d => if d = a then n else assign ts d

def check (ts : Requests) := ts.all fun t => decide (legal t.1 t.2 ∧ assign ts t.1 = t.2)

theorem found (ts : Requests) (d : FilingBounds) :
    (d,assign ts d) ∈ ts ∨ assign ts d = min d.collectible d.lower := by
  induction ts with
  | nil => exact .inr rfl
  | cons t ts ih =>
    obtain ⟨a,n⟩ := t
    rw [assign]
    split
    · subst a; exact .inl (List.mem_cons_self ..)
    exact ih.imp_left (List.mem_cons_of_mem _)

theorem recover (ts : Requests) (f : FilingBounds → Nat)
    (h : ∀ t ∈ ts, f t.1 = t.2) (t) (ht : t ∈ ts) : assign ts t.1 = t.2 := by
  induction ts with
  | nil => cases ht
  | cons u us ih =>
    obtain ⟨a,n⟩ := u
    rw [assign]
    split
    · next e =>
      have hit : f a = n := h _ (List.mem_cons_self ..)
      exact hit.symm.trans ((congrArg f e.symm).trans (h t ht))
    next e =>
      rcases List.mem_cons.mp ht with rfl | mem
      · exact False.elim (e rfl)
      exact ih (fun x m => h x (List.mem_cons_of_mem _ m)) mem

theorem check_iff (ts : Requests) :
    check ts = true ↔ ∀ t ∈ ts, legal t.1 t.2 ∧ assign ts t.1 = t.2 := by
  simp [check,List.all_eq_true]

end Obligations.Audit.BookEffective
