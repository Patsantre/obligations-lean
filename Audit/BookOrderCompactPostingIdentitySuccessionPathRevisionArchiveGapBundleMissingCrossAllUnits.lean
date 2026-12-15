import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossTimeline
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
namespace Cross


namespace RecordBook
variable {I : Type} (ed : I → Edition P) (ids : List I) (x : Coordinate)

def emitted (s : Slot P) :=
  ∃ j c, includes (ed j) x c ∧ ∃ a, value (ed j) x c = .ok a ∧ a x.unit = s

def linked :=
  ∀ x j k c d, includes (ed j) x c → includes (ed k) x d → Chain x (ed j) (ed k)

def candidatesAt :=
  ids.bind fun j =>
    ((obligations (ed j).book).filter fun c =>
      decide (code c.target = x.debt ∧ x.unit < c.face ∧
        (ed j).book.input.seen.before x.cut = false)).bind fun c =>
          match value (ed j) x c with
          | .ok a => [a x.unit]
          | .error _ => []

def lookupAt := (candidatesAt ed ids x).head?

theorem candidates_exact (all : ∀ i, i ∈ ids) (s : Slot P) :
    s ∈ candidatesAt ed ids x ↔ emitted ed x s := by
  simp only [candidatesAt,Consistency.Composition.member_bind,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨j,_,c,⟨m,h,l,t⟩,p⟩
    cases e : value (ed j) x c with
    | error => simp [e] at p
    | ok a =>
      simp [e] at p
      exact ⟨j,c,⟨⟨m,h⟩,l,t⟩,a,e,p.symm⟩
  rintro ⟨j,c,⟨⟨m,h⟩,l,t⟩,a,e,rfl⟩
  exact ⟨j,all j,c,⟨m,h,l,t⟩,by simp [e]⟩

theorem lookup_exact (all : ∀ i, i ∈ ids) (paths : linked ed) (s : Slot P) :
    lookupAt ed ids x = some s ↔ emitted ed x s := by
  have one (y : Slot P) (a : emitted ed x y) (b : emitted ed x s) : y = s := by
    obtain ⟨i,c,u,f,l,rfl⟩ := a
    obtain ⟨j,d,v,g,r,rfl⟩ := b
    exact fixedValue _ _ _ _ _ _ u v (paths x i j c d u v) _ l r
  unfold lookupAt
  cases h : candidatesAt ed ids x with
  | nil => rw [← candidates_exact _ _ _ all,h]; simp
  | cons y ys =>
    have m := (candidates_exact _ _ _ all y).mp (by rw [h]; exact .head _)
    constructor
    · intro e; cases e; exact m
    intro k
    exact congrArg some (one y m k)

theorem coveredAt (all : ∀ i, i ∈ ids) (paths : linked ed)
    (ok : ∀ j, histories (ed j).kind (ed j).docs (ed j).book) :
    (∃ s, lookupAt ed ids x = some s) ↔ ∃ j c, includes (ed j) x c := by
  simp only [lookup_exact _ _ _ all paths]
  constructor
  · rintro ⟨_,j,c,h,_⟩
    exact ⟨j,c,h⟩
  rintro ⟨j,c,h⟩
  obtain ⟨a,u⟩ := available _ _ (ok j) c h
  exact ⟨_,j,c,h,a,u,rfl⟩
end RecordBook

end Cross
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
