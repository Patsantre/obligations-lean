import Audit.BookSharedMatrixRange
namespace Obligations.Audit.BookSharedMatrix
open BookMatrix PluralObligation Consistency Composition
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n m : Nat}

theorem attained (ps : List (Matrix n m)) (ne : ps ≠ []) (i : Fin n) (j : Fin m) :
    ∃ p ∈ ps, p i j = peak ps i j := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    change ∃ q ∈ p :: ps, q i j = max (p i j) (peak ps i j)
    by_cases le : peak ps i j ≤ p i j
    · exact ⟨p,by simp,by omega⟩
    have h : ps ≠ [] := by
      rintro rfl
      exact le (Nat.zero_le _)
    obtain ⟨q,u,e⟩ := ih h
    exact ⟨q,List.mem_cons_of_mem _ u,by omega⟩

theorem collect {α : Type} (pool : List α) (k : Nat) (p : Fin k → α → Prop)
    (all : ∀ i, ∃ x ∈ pool, p i x) :
    ∃ xs : List α, xs.length ≤ k ∧ (∀ x ∈ xs, x ∈ pool) ∧ ∀ i, ∃ x ∈ xs, p i x := by
  induction k with
  | zero => exact ⟨[],Nat.le_refl _,by simp,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨a,m,h⟩ := all 0
    obtain ⟨xs,le,u,v⟩ := ih (fun i => p i.succ) (fun i => all i.succ)
    refine ⟨a::xs,Nat.succ_le_succ le,?_,?_⟩
    · intro x t
      rcases List.mem_cons.mp t with rfl | r
      · exact m
      exact u x r
    intro i
    refine Fin.cases ⟨a,List.mem_cons_self ..,h⟩ (fun j => ?_) i
    obtain ⟨x,t,b⟩ := v j
    exact ⟨x,List.mem_cons_of_mem _ t,b⟩

def small (ps qs : List (Matrix n m)) :=
  qs.length ≤ max n m ∧ ∀ q ∈ qs, q ∈ ps

theorem sampled (ps : List (Matrix n m)) (ne : ps ≠ []) (k : Nat) (le : k ≤ max n m)
    (a : Fin k → Fin n) (b : Fin k → Fin m) :
    ∃ qs, small ps qs ∧ ∀ i, peak ps (a i) (b i) = peak qs (a i) (b i) := by
  obtain ⟨qs,l,s,w⟩ := collect ps k (fun i p => p (a i) (b i) = peak ps (a i) (b i))
    (fun i => attained ps ne (a i) (b i))
  have covers (xs : List (Matrix n m)) := (peakExact xs (peak xs)).mp (fun _ _ => Nat.le_refl _)
  have back := (peakExact qs (peak ps)).mpr (fun q h => covers ps q (s q h))
  refine ⟨qs,⟨Nat.le_trans l le,s⟩,?_⟩
  intro i
  obtain ⟨q,u,e⟩ := w i
  exact Nat.le_antisymm (e ▸ covers qs q u (a i) (b i)) (back _ _)

theorem smallExact (r : Vector n) (c : Vector m) (ps : List (Matrix n m)) :
    (∃ x, common r c ps x) ↔ ∀ qs, small ps qs → ∃ x, common r c qs x := by
  constructor
  · rintro ⟨x,v,h⟩ qs u
    exact ⟨x,v,fun q t => h q (u.2 q t)⟩
  intro h
  by_cases ne : ps = []
  · subst ps
    exact h [] ⟨Nat.zero_le _,fun _ u => u⟩
  have ok (qs) (u : small ps qs) := (existsExact ..).mp (h qs u)
  apply (existsExact ..).mpr
  refine ⟨(ok [] ⟨Nat.zero_le _,by simp⟩).1,?_,?_⟩
  · intro i
    obtain ⟨qs,u,e⟩ := sampled ps ne m (Nat.le_max_right ..) (fun _ => i) id
    have row : peak ps i = peak qs i := funext e
    unfold debits
    rw [row]
    exact (ok qs u).2.1 i
  intro j
  obtain ⟨qs,u,e⟩ := sampled ps ne n (Nat.le_max_left ..) id (fun _ => j)
  have col : (fun i => peak ps i j) = (fun i => peak qs i j) := funext e
  unfold receipts
  rw [col]
  exact (ok qs u).2.2 j

end Obligations.Audit.BookSharedMatrix
