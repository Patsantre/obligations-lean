import Audit.BookOrderCompactPostingIdentityIndex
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

variable (cs : List (Card P)) (ts : List (Target P)) (ds : List DebtId)

theorem canonical (f : DebtId → Option (Card P)) (ok : faithful cs ts ds f) :
    lookup cs = f := by
  funext d
  cases h : lookup cs d with
  | some c =>
    obtain ⟨m,e⟩ := found _ _ _ h
    rw [← e,ok.1 c m]
  | none =>
    cases k : f d with
    | none => rfl
    | some c =>
      obtain ⟨m,e⟩ := ok.2.2.2 d c k
      obtain ⟨z,u⟩ := present cs c m
      rw [e,h] at u
      contradiction

theorem index_exact : checkIndex cs ts ds = true ↔ faithful cs ts ds (lookup cs) := by
  simp only [checkIndex,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    refine ⟨a,?_,c,found cs⟩
    intro t h
    have v := b t h
    cases u : lookup cs (code t) with
    | none => rw [u] at v; contradiction
    | some x => exact ⟨x,rfl,by simpa [u] using v⟩
  rintro ⟨a,b,c,_⟩
  refine ⟨⟨a,?_⟩,c⟩
  intro t m
  obtain ⟨x,h,e⟩ := b t m
  rw [h]
  exact congrArg some e

theorem exists_index : checkIndex cs ts ds = true ↔ ∃ f, faithful cs ts ds f := by
  rw [index_exact]
  exact ⟨fun h => ⟨_,h⟩,fun ⟨f,h⟩ => by rw [canonical cs ts ds f h]; exact h⟩

theorem noCollision (ok : checkIndex cs ts ds = true) (t u : Target P)
    (a : t ∈ ts) (b : u ∈ ts) : code t = code u ↔ t = u := by
  have targets := ((index_exact ..).mp ok).2.1
  obtain ⟨x,h,rfl⟩ := targets t a
  obtain ⟨y,k,rfl⟩ := targets u b
  constructor
  · intro e
    rw [e,k] at h
    cases h
    rfl
  exact congrArg code

end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
