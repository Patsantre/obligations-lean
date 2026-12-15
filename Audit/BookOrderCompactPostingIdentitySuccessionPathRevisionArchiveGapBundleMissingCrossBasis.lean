import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossTriage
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


/-- Для одной единицы сохраняем начальную запись или последний затронувший её документ. -/
abbrev Basis (P : Type) := _root_.Sum (Slot P) (Deed P)

def basis (i : Nat) (base : Basis P) : List (Deed P) → Basis P
  | [] => base
  | d :: ds => basis i (if inside (scope d) i then .inr d else base) ds

def denotes (seen : Moment) (ch : ClaimTransfer.Character) (slot : Slot P) : Basis P → Prop
  | .inl start => slot = start
  | .inr d => ∃ s, proven seen ch d s ∧ slot = ⟨s.next,some (date d)⟩

variable (i : Nat) (seen : Moment) (ch : ClaimTransfer.Character)

theorem finalSlot (c : Card P) (a b : Layout P) (ds : List (Deed P))
    (ok : Valid c seen ch a ds b) (base : Basis P) (init : denotes seen ch (a i) base) :
    denotes seen ch (b i) (basis i base ds) := by
  induction ok generalizing base with
  | done => exact init
  | @step a b d ds s p _ _ ih =>
    rw [basis]
    apply ih
    rw [write,(recorded _ _ _ _ p).2]
    split
    · exact ⟨s,p,by rw [(recorded _ _ _ _ p).1]⟩
    exact init

theorem determined (later : Moment) (other : ClaimTransfer.Character)
    (b : Basis P) (x y : Slot P) (l : denotes seen ch x b) (r : denotes later other y b) :
    x = y := by
  cases b with
  | inl a => exact Eq.trans l (Eq.symm r)
  | inr d =>
    obtain ⟨s,p,rfl⟩ := l
    obtain ⟨t,q,rfl⟩ := r
    rw [next_unique _ _ _ _ _ _ p q]

def atUnit (cut : Moment) (f : File P) :=
  basis i (.inl (initial f.source i)) (visible cut (chronological f))

theorem atUnit_valid (cut : Moment) (f : File P) (a : Layout P)
    (h : possible cut seen f a) : denotes seen f.character (a i) (atUnit i cut f) := by
  have v := ((run_exact ..).mp ((recover ..).mpr h)).2
  exact finalSlot i seen f.character f.source (initial f.source) a _ v _ rfl

theorem sameUnit (cut later last : Moment) (f g : File P) (a b : Layout P)
    (l : possible cut seen f a) (r : possible last later g b)
    (same : atUnit i cut f = atUnit i last g) : a i = b i := by
  have left := atUnit_valid i seen cut f a l
  rw [same] at left
  exact determined _ _ _ _ _ _ _ left (atUnit_valid i later last g b r)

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
