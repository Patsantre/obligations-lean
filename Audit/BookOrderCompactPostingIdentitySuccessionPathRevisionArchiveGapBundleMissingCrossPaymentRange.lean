import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossPaymentCriterion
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

variable (f : Source files → String) (vs : J → List (Voucher P))
local notation "fits" => localState files watch js cs f vs
local notation "lower" => forced files watch js cs key f vs
def permitted (t : K) : State :=
  fun d u n => ∀ l, key l = t → ∃ a, fits l a ∧ a d u n
local notation "upper" => permitted files watch js cs key f vs

def explainsGroup (a : K → State) := ∀ l, fits l (a (key l))

theorem extremesExact (pairs : pairStates files watch js cs key f vs) :
    explainsGroup files watch js cs key f vs lower ∧
    explainsGroup files watch js cs key f vs upper := by
  refine ⟨forced_exact _ _ _ _ _ _ _ pairs,?_⟩
  intro l
  have preserve (d u n) (p : Prop) (h : ∀ a, fits l a → (a d u n ↔ p)) :
      upper (key l) d u n ↔ p := by
    constructor
    · intro k
      obtain ⟨a,u,v⟩ := k l rfl
      exact (h a u).mp v
    intro hp m e
    obtain ⟨a,x,y⟩ := pairs m l e
    exact ⟨a,x,(h a y).mpr hp⟩
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro d n s t c g m e
    obtain ⟨a,u,v⟩ := g m e
    exact ⟨a,u,u.1.1.1 d n s t c v⟩
  · intro x r i h
    constructor
    · intro m e
      obtain ⟨a,u,_⟩ := pairs m l e
      exact ⟨a,u,(u.1.1.2.1 x r i h).1⟩
    intro g
    obtain ⟨a,u,v⟩ := g l rfl
    exact (u.1.1.2.1 x r i h).2 v
  · apply (History.faithful_iff ..).mpr
    intro q i m
    exact preserve _ _ _ _ (fun a h => (History.faithful_iff ..).mp h.1.1.2.2 q i m)
  · intro s i x y
    exact preserve _ _ _ _ (fun a h => h.1.2 s i x y)
  intro s r i x y
  exact preserve _ _ _ _ (fun a h => h.2 s r i x y)

local notation "valid" => explainsGroup files watch js cs key f vs

theorem upperBound (a : K → State) (h : valid a) (t : K)
    (d u n) (m : a t d u n) : upper t d u n := by
  rintro l rfl
  exact ⟨_,h l,m⟩

theorem uncertainty (pairs : pairStates files watch js cs key f vs) (t : K) (d u n) :
    (¬lower t d u n) ∧ upper t d u n ↔
      (∃ a, valid a ∧ ¬a t d u n) ∧ (∃ a, valid a ∧ a t d u n) := by
  obtain ⟨lo,hi⟩ := extremesExact _ _ _ _ _ _ _ pairs
  constructor
  · exact fun h => ⟨⟨_,lo,h.1⟩,⟨_,hi,h.2⟩⟩
  rintro ⟨⟨a,p,x⟩,⟨b,q,y⟩⟩
  exact ⟨fun h => x (forced_least _ _ _ _ _ _ _ a p t d u n h),
    upperBound _ _ _ _ _ _ _ b q t d u n y⟩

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
