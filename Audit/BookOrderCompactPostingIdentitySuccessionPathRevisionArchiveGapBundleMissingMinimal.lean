import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingMask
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
namespace Missing

variable (pool : List Mask)
def minimal (m : Mask) := m ∈ pool ∧ ∀ b ∈ pool, subset b m → b = m

def reduce := pool.filter fun a => pool.all fun b => !sub b a || decide (b = a)

theorem reduce_exact (m : Mask) : m ∈ reduce pool ↔ minimal pool m := by
  simp only [reduce,List.mem_filter,List.all_eq_true,minimal]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro b
  apply forall_congr'
  intro _
  rw [← sub_exact]
  cases sub b m <;> simp

theorem descend (m : Mask) (h : m ∈ pool) : ∃ b ∈ reduce pool, subset b m := by
  suffices ∀ n, ∀ a ∈ pool, cost a ≤ n → ∃ b ∈ reduce pool, subset b a from
    this _ m h (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro a u k
    refine ⟨a,(reduce_exact ..).mpr ⟨u,?_⟩,rfl,fun _ e => e⟩
    intro b _ subB
    exact (strictCost _ _ subB).resolve_right (by omega)
  | succ n ih =>
    intro a u k
    by_cases small : minimal pool a
    · exact ⟨a,(reduce_exact ..).mpr small,rfl,fun _ e => e⟩
    have lower : ∃ b ∈ pool, subset b a ∧ b ≠ a := by
      apply Classical.byContradiction
      intro neg
      apply small
      refine ⟨u,?_⟩
      intro b v w
      exact Classical.byContradiction (fun ne => neg ⟨b,v,w,ne⟩)
    obtain ⟨b,v,w,ne⟩ := lower
    have lt := (strictCost _ _ w).resolve_left ne
    obtain ⟨c,j,l⟩ := ih b v (by omega)
    exact ⟨c,j,transitive _ _ _ l w⟩

def necessary (i : Nat) := !(reduce pool).isEmpty &&
  (reduce pool).all (fun m => decide (uses m i))

theorem nonempty {A : Type} (xs : List A) : (!xs.isEmpty) = true ↔ ∃ x, x ∈ xs := by
  cases xs with
  | nil => simp [List.isEmpty]
  | cons x xs => exact ⟨fun _ => ⟨x,.head _⟩,fun _ => rfl⟩

theorem necessary_exact (i : Nat) : necessary pool i = true ↔
    (∃ m, m ∈ pool) ∧ ∀ m ∈ pool, uses m i := by
  simp only [necessary,Bool.and_eq_true,nonempty,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨m,u⟩,all⟩
    refine ⟨⟨m,((reduce_exact ..).mp u).1⟩,?_⟩
    intro a v
    obtain ⟨b,k,e⟩ := descend pool a v
    exact e.2 i (all _ k)
  rintro ⟨⟨m,u⟩,all⟩
  obtain ⟨b,k,_⟩ := descend pool m u
  exact ⟨⟨b,k⟩,fun a v => all a ((reduce_exact ..).mp v).1⟩

end Missing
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
