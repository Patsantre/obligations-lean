import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossBacking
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
variable (f : File P) (cut seen : Moment) (a : Layout P)

def replayAt := replay f.source seen f.character (initial f.source)
  (visible cut (chronological f))

theorem initialSegment (endState : Layout P) (ok : possible seen seen f endState)
    (time : seen.before cut = false) :
    ∃ b, replayAt f cut seen = .ok b ∧
      Valid f.source seen f.character b (interval cut seen f) endState := by
  have v := ((run_exact ..).mp ((recover ..).mpr ok)).2
  change Valid f.source seen f.character (initial f.source)
    ((sort f.deeds).filter (active seen)) endState at v
  rw [splitDates cut seen time _ (ordered_sort _),divide] at v
  obtain ⟨b,h,t⟩ := v
  exact ⟨b,(replay_exact ..).mpr h,t⟩

theorem admissible :
    possible cut seen f a ↔ replayAt f cut seen = .ok a ∧ ∀ d ∈ f.deeds, stable cut seen d := by
  rw [← recover,run_exact,explains,replayAt,replay_exact]
  simp only [chronological,mem_sort,and_comm]

variable (e : Edition P) (x : Coordinate)

def includes (c : Card P) :=
  present x e c ∧ x.unit < c.face ∧ e.book.input.seen.before x.cut = false

def value (c : Card P) :=
  replayAt (groupFor e.kind e.docs c) x.cut e.book.input.seen

theorem available (ok : histories e.kind e.docs e.book) (c : Card P) (h : includes e x c) :
    ∃ b, value e x c = .ok b := by
  obtain ⟨_,_,all⟩ := ok
  obtain ⟨⟨a,p⟩,_⟩ := all c h.1.1
  obtain ⟨b,w,_⟩ := initialSegment _ _ _ a p h.2.2
  exact ⟨b,w⟩

theorem fixedValue (other : Edition P) (c d : Card P) (l : includes e x c)
    (r : includes other x d) (path : Chain x e other)
    (b : Layout P) (u : value e x c = .ok a) (v : value other x d = .ok b) :
    a x.unit = b x.unit := by
  have same := chainBasis _ _ _ path c d l.1 r.1
  unfold value replayAt at u v
  have p := finalSlot x.unit _ _ _ _ _ _ ((replay_exact ..).mp u)
    (.inl (initial c x.unit)) rfl
  have q := finalSlot x.unit _ _ _ _ _ _ ((replay_exact ..).mp v)
    (.inl (initial d x.unit)) rfl
  change denotes _ _ _ (sourceAt x e c) at p
  rw [same] at p
  exact determined _ _ _ _ _ _ _ p q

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
