import Audit.BookOrderCompactPostingCovered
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

def extend (z : Snapshot P) (ps : List (Pair P)) : Snapshot P :=
  {z with spans := bothParts ps ++ z.spans}

def traced (z : Snapshot P) (a : State) (ps : List (Pair P)) :=
  ∃ r, resultOf z = .ok r ∧ r.book.records = z.records ∧ recordedBoth (pairs r) a ∧
    (∀ s ∈ z.spans, accountsFor r a s) ∧
    (∀ p ∈ ps, ∀ b, accountsFor r a (matchedSpan p b)) ∧
    ∀ p ∈ pairs r, ∀ b,
      r.remaining (matchedSpan p b).target p.item.effective (.part (part p b)) = .ok 0

theorem extended_exact (z : Snapshot P) (a : State) (ps : List (Pair P))
    (inside : ∀ r, resultOf z = .ok r → ∀ p ∈ pairs r, p ∈ ps) :
    explainsSnapshot (extend z ps) a ↔ traced z a ps := by
  constructor
  · rintro ⟨r,h,e,k,m⟩
    have all (p) (u : p ∈ ps) (b) := m (matchedSpan p b)
      (List.mem_append_of_mem_left _ ((bothParts_exact ..).mpr ⟨p,u,b,rfl⟩))
    exact ⟨r,h,e,k,fun s u => m s (List.mem_append_of_mem_right _ u),all,
      fun p u b => zero_on_posting _ _ _ _ k u (all p (inside _ h _ u) b)⟩
  rintro ⟨r,h,e,k,m,all,_⟩
  refine ⟨r,h,e,k,?_⟩
  intro s u
  rcases splitMem _ _ u with w|w
  · obtain ⟨p,v,b,rfl⟩ := (bothParts_exact ..).mp w
    exact all p v b
  exact m s w

end Posting
end History
end Obligations.Audit.FiniteConsistency
