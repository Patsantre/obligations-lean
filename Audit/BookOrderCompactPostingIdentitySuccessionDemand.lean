import Audit.BookOrderCompactPostingIdentitySuccessionEvidence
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

abbrev Register (P : Type) := DebtId → Option (Material P)

structure Demand (P : Type) where
  span : Span P
  roles : Roles P

variable (q : Demand P)
def within (i : Nat) := q.span.lo ≤ i ∧ i < q.span.lo + q.span.size
def address := code q.span.target

theorem units (s : Span P) (n i : Nat) :
    (∃ x ∈ cells s n, x.unit = i) ↔ s.lo ≤ i ∧ i < s.lo + n := by
  induction n generalizing i with
  | zero => simp [cells]
  | succ n ih =>
    rw [cells]
    constructor
    · rintro ⟨x,h,rfl⟩
      rcases List.mem_cons.mp h with rfl|e
      · simp [atIndex]; omega
      have k := (ih x.unit).mp ⟨x,e,rfl⟩
      omega
    intro k
    by_cases same : s.lo+n = i
    · exact ⟨_,List.Mem.head _,same⟩
    obtain ⟨x,m,e⟩ := (ih i).mpr (by omega)
    exact ⟨x,.tail _ m,e⟩

def authorized (v : Frame P) :=
  ∀ i, within q i → v.parties i = some q.roles

def checkRoles (v : Frame P) :=
  (cells q.span q.span.size).all (fun x => decide (v.parties x.unit = some q.roles))

theorem roles_exact (v : Frame P) : checkRoles q v = true ↔ authorized q v := by
  simp only [checkRoles,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h i m
    obtain ⟨x,k,rfl⟩ := (units ..).mpr m
    exact h x k
  exact fun h x k => h _ ((units ..).mp ⟨x,k,rfl⟩)

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
