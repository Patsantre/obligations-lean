import Audit.BookOrderCompactPostingAutomatic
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

variable (p : Pair P) (side : Bool)
def matchedSpan : Span P :=
  ⟨if side then p.active else p.passive,p.item.effective,(part p side).lo,p.item.units⟩

theorem segment_eq : segment (matchedSpan p side) p.item.units = part p side := by
  cases side <;> rfl

def bothParts (ps : List (Pair P)) :=
  ps.bind fun x => [matchedSpan x true,matchedSpan x false]

theorem bothParts_exact (ps : List (Pair P)) (s : Span P) :
    s ∈ bothParts ps ↔ ∃ x ∈ ps, ∃ b, matchedSpan x b = s := by
  rw [bothParts,Consistency.Composition.member_bind]
  constructor
  · rintro ⟨x,h,k⟩
    simp at k
    rcases k with rfl|rfl
    · exact ⟨x,h,true,rfl⟩
    exact ⟨x,h,false,rfl⟩
  rintro ⟨x,h,b,rfl⟩
  exact ⟨x,h,by cases b <;> simp⟩

theorem zero_on_posting (r : Setoff.Result P) (a : State) (h : recordedBoth (pairs r) a)
    (m : p ∈ pairs r) (v : accountsFor r a (matchedSpan p side)) :
    r.remaining (matchedSpan p side).target p.item.effective (.part (part p side)) = .ok 0 := by
  obtain ⟨_,k,run,eq⟩ := v
  have paid := atPosting _ _ h _ m side
  change amount a (key p side) p.item.effective (segment (matchedSpan p side) p.item.units) + k =
    p.item.units at eq
  rw [segment_eq,paid] at eq
  change r.remaining _ p.item.effective (.part (segment (matchedSpan p side) p.item.units)) = .ok k at run
  rw [segment_eq,show k = 0 by omega] at run
  exact run

end Posting
end History
end Obligations.Audit.FiniteConsistency
