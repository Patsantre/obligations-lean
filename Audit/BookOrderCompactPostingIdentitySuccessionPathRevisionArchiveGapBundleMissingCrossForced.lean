import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossPayments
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

namespace Family
open RecordBook
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable {I : Type} (cs : I → Packet P) (ids : List I) (start : I)
variable [DecidableEq (Source files)]

variable {K : Type} (key : I × Bool → K)

def localState (f : Source files → String) (vs : J → List (Voucher P)) (l : I × Bool)
    (a : State) :=
  pinned (returns files f js) watch (Refunds.point files f) vs a ∧ confirmed a (stamps cs l)

/-- Оплата, которую вынуждает хотя бы одна версия группы. -/
def forced (f : Source files → String) (vs : J → List (Voucher P)) (t : K) : State :=
  fun d u n => ∃ l, key l = t ∧ ∀ a, localState files watch js cs f vs l a → a d u n

variable (f : Source files → String) (vs : J → List (Voucher P))
local notation "fits" => localState files watch js cs f vs
local notation "least" => forced files watch js cs key f vs
def pairStates := ∀ l m, key l = key m → ∃ a, fits l a ∧ fits m a

theorem forced_exact (pairs : pairStates files watch js cs key f vs) (l : I × Bool) :
    fits l (least (key l)) := by
  have preserve (d u n) (p : Prop) (h : ∀ a, fits l a → (a d u n ↔ p)) :
      least (key l) d u n ↔ p := by
    constructor
    · rintro ⟨m,e,g⟩
      obtain ⟨a,x,y⟩ := pairs m l e
      exact (h a y).mp (g a x)
    exact fun hp => ⟨l,rfl,fun a k => (h a k).mpr hp⟩
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · rintro d n s t c ⟨m,e,g⟩
    exact ⟨m,e,fun a k => k.1.1.1 d n s t c (g a k)⟩
  · intro x r i h
    refine ⟨⟨l,rfl,fun a k => (k.1.1.2.1 x r i h).1⟩,?_⟩
    rintro ⟨m,e,g⟩
    obtain ⟨a,u,v⟩ := pairs m l e
    exact (v.1.1.2.1 x r i h).2 (g a u)
  · apply (History.faithful_iff ..).mpr
    intro q i m
    exact preserve _ _ _ _ (fun a h => (History.faithful_iff ..).mp h.1.1.2.2 q i m)
  · intro s i x y
    exact preserve _ _ _ _ (fun a h => h.1.2 s i x y)
  intro s r i x y
  exact preserve _ _ _ _ (fun a h => h.2 s r i x y)

theorem forced_least (a : K → State) (h : ∀ l, fits l (a (key l))) (t : K)
    (d u n) (m : least t d u n) : a t d u n := by
  obtain ⟨l,rfl,g⟩ := m
  exact g _ (h l)

end Family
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
