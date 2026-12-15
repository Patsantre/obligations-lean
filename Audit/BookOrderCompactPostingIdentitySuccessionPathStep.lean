import Audit.BookOrderCompactPostingIdentitySuccessionShares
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

structure Step (P : Type) where
  key : DebtId
  part : Portion
  start : Moment
  effective : Moment
  prior : Roles P
  next : Roles P

structure Slot (P : Type) where
  current : Roles P
  last : Option Moment

abbrev Layout (P : Type) := Nat → Slot P
def initial (c : Card P) : Layout P :=
  fun _ => ⟨⟨.sole c.target.debtor,c.target.creditor⟩,none⟩

variable (c : Card P) (s : Step P) (a : Layout P)
def write : Layout P :=
  fun i => if inside s.part i then ⟨s.next,some s.effective⟩ else a i

def permits (i : Nat) :=
  (a i).current = s.prior ∧ ((a i).last.all (fun t => t.before s.start)) = true

instance (i : Nat) : Decidable (permits s a i) := by unfold permits; infer_instance

def enabled :=
  s.key = code c.target ∧ s.part.lo < s.part.hi ∧ s.part.hi ≤ c.face ∧
  s.effective.before s.start = false ∧ ∀ i, inside s.part i → permits s a i

def every (lo : Nat) : Nat → Bool
  | 0 => true
  | n+1 => every lo n && decide (permits s a (lo+n))

theorem every_exact (lo n : Nat) : every s a lo n = true ↔
    ∀ i, lo ≤ i → i < lo+n → permits s a i := by
  induction n with
  | zero => simp [every]; intros; omega
  | succ n ih =>
    rw [every,Bool.and_eq_true,ih,decide_eq_true_eq]
    constructor
    · rintro ⟨h,k⟩ i l u
      by_cases e : i = lo+n
      · exact e.symm ▸ k
      exact h i l (by omega)
    exact fun h => ⟨fun i l u => h i l (by omega),h _ (by omega) (by omega)⟩

def allows :=
  decide (s.key = code c.target ∧ s.part.lo < s.part.hi ∧ s.part.hi ≤ c.face ∧
    s.effective.before s.start = false) && every s a s.part.lo (s.part.hi-s.part.lo)

theorem allows_exact : allows c s a = true ↔ enabled c s a := by
  rw [allows,Bool.and_eq_true,decide_eq_true_eq,every_exact]
  constructor
  · rintro ⟨⟨k,l,u,e⟩,v⟩
    exact ⟨k,l,u,e,fun i h => v i h.1 (by have := h.2; omega)⟩
  rintro ⟨k,l,u,e,v⟩
  exact ⟨⟨k,l,u,e⟩,fun i x y => v i ⟨x,by omega⟩⟩

end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
