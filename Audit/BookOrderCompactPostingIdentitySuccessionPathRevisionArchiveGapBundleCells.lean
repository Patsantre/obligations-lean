import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapUnits
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Posting
open Refunds
namespace IdentityCheck
namespace Succession
namespace Path
namespace Revision
namespace Archive
namespace Gap
namespace Bundle

open Distribution (pick cells count cell_mem counted)

theorem agree (n : Nat) (f g : Nat → Bool) (h : ∀ i, i < n → f i = g i) :
    Distribution.cells f n = Distribution.cells g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Distribution.cells,Distribution.cells,h n (by omega),ih (fun i a => h i (by omega))]

theorem length_cells (n : Nat) (f : Nat → Bool) :
    (Distribution.cells f n).length = Distribution.count f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Distribution.cells]
    cases e : f n <;> simp [ih,Distribution.count,unitSum,e]

theorem picked (n k : Nat) (xs : List Portion) (m : xs ∈ pick n k) :
    xs.length = k ∧ ∃ f, xs = Distribution.cells f n := by
  induction n generalizing k xs with
  | zero =>
    rw [pick] at m
    split at m
    · next e => simp at m; subst xs; exact ⟨e.symm,fun _ => false,rfl⟩
    contradiction
  | succ n ih =>
    have extend (ys : List Portion) (f : Nat → Bool) (e : ys = Distribution.cells f n)
        (b : Bool) : ∃ g, (if b then (⟨n,n+1⟩ : Portion)::ys else ys) = Distribution.cells g (n+1) := by
      let g := fun i => if i = n then b else f i
      have eq := agree n f g (by intro i h; simp [g,Nat.ne_of_lt h])
      exact ⟨g,by rw [Distribution.cells,← eq,← e]; simp [g]⟩
    cases k with
    | zero =>
      simp [pick] at m
      subst xs
      refine ⟨rfl,fun _ => false,?_⟩
      clear ih extend
      generalize n+1 = t
      induction t with
      | zero => rfl
      | succ t ih => simp [Distribution.cells,← ih]
    | succ k =>
      rw [pick,inUnion] at m
      rcases m with e|e
      · split at e
        · obtain ⟨l,f,h⟩ := ih _ _ e
          exact ⟨l,extend _ _ h false⟩
        contradiction
      obtain ⟨ys,u,rfl⟩ := List.mem_map.mp e
      obtain ⟨l,f,h⟩ := ih _ _ u
      exact ⟨by simp [l],extend _ _ h true⟩

def selectedUnit (xs : List Portion) (i : Nat) := xs.any fun x => decide (inside x i)

theorem selected_exact (n : Nat) (f : Nat → Bool) (i : Nat) :
    selectedUnit (Distribution.cells f n) i = true ↔ i < n ∧ f i = true := by
  simp only [selectedUnit,List.any_eq_true,cell_mem,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨u,h,k,rfl⟩,w⟩
    change u ≤ i ∧ i < u+1 at w
    have e : i = u := by omega
    exact e.symm ▸ ⟨h,k⟩
  rintro ⟨h,k⟩
  exact ⟨_,⟨i,h,k,rfl⟩,Nat.le_refl _,Nat.lt_succ_self _⟩

theorem canonicalCells (n : Nat) (xs : List Portion) (f : Nat → Bool)
    (e : xs = Distribution.cells f n) (cap : Nat) (b : ∀ x ∈ xs, x.hi ≤ cap) :
    xs = Distribution.cells (selectedUnit xs) cap := by
  subst xs
  have grow (k : Nat) (h : cap ≤ k) :
      Distribution.cells (selectedUnit (Distribution.cells f n)) k =
      Distribution.cells (selectedUnit (Distribution.cells f n)) cap := by
    induction h with
    | refl => rfl
    | @step i le ih =>
      rw [Distribution.cells,if_neg _,ih]
      intro t
      obtain ⟨x,m,u⟩ := List.any_eq_true.mp t
      have := (of_decide_eq_true u).2
      exact Nat.not_lt_of_ge (Nat.le_trans (b x m) le) this
  have eq := agree n f (selectedUnit (Distribution.cells f n)) (by
    intro i h
    have k := selected_exact n f i
    cases t : f i <;> simp [h,t] at k ⊢ <;> simp [k])
  by_cases h : cap ≤ n
  · exact eq.trans (grow n h)
  have tail (k : Nat) (a : n ≤ k) : Distribution.cells (selectedUnit (Distribution.cells f n)) k =
      Distribution.cells (selectedUnit (Distribution.cells f n)) n := by
    induction a with
    | refl => rfl
    | @step i le ih =>
      rw [Distribution.cells,if_neg _,ih]
      exact fun t => Nat.not_lt_of_ge le ((selected_exact ..).mp t).1
  exact eq.trans (tail cap (by omega)).symm

end Bundle
end Gap
end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
