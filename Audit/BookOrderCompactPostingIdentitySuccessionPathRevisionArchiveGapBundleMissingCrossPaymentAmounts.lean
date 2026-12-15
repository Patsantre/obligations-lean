import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossPaymentMix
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
local notation "lower" => forced files watch js cs key f vs
local notation "upper" => permitted files watch js cs key f vs
local notation "valid" => explainsGroup files watch js cs key f vs

theorem amountRange (pairs : pairStates files watch js cs key f vs)
    (t : K) (d : DebtId) (u : Moment) (x : Portion) (n : Nat) :
    (∃ a, valid a ∧ amount (a t) d u x = n) ↔
      amount (lower t) d u x ≤ n ∧ n ≤ amount (upper t) d u x := by
  obtain ⟨lo,hi⟩ := extremesExact _ _ _ _ _ _ _ pairs
  constructor
  · rintro ⟨a,h,rfl⟩
    exact ⟨bitMono _ _ (forced_least _ _ _ _ _ _ _ a h t d u) _ _,
      bitMono _ _ (upperBound _ _ _ _ _ _ _ a h t d u) _ _⟩
  rintro ⟨l,r⟩
  obtain ⟨pick,e⟩ := betweenBits _ _ (forced_least _ _ _ _ _ _ _ _ hi t d u)
    x.lo (x.hi-x.lo) n l r
  refine ⟨_,mixValid _ _ _ _ _ _ _ _ _ lo hi pick,?_⟩
  apply Eq.trans _ e
  unfold amount
  apply congrArg (fun w => unitSum w x.lo (x.hi-x.lo))
  funext i
  dsimp only [mix]
  split <;> rfl

def explainsBooks (a : K → State) :=
  ∀ i b, pinned (returns files f js) watch (Refunds.point files f) vs (a (key (i,b))) ∧
    traced ((cs i).frame b) (a (key (i,b))) (cs i).areas

theorem booksExact (ok : ∀ i, (cs i).admitted files watch eqs js qs es f) (a : K → State) :
    explainsBooks files watch js cs key f vs a ↔ valid a := by
  constructor
  · rintro h ⟨i,b⟩
    exact ⟨(h i b).1,((cs i).paymentRows _ _ _ _ _ _ _ (ok i) b _).mpr (h i b).2⟩
  intro h i b
  exact ⟨(h (i,b)).1,((cs i).paymentRows _ _ _ _ _ _ _ (ok i) b _).mp (h (i,b)).2⟩

theorem bookAmounts (ok : ∀ i, (cs i).admitted files watch eqs js qs es f)
    (t : K) (d : DebtId) (u : Moment) (x : Portion) (n : Nat) :
    (∃ a, explainsBooks files watch js cs key f vs a ∧ amount (a t) d u x = n) ↔
      pairStates files watch js cs key f vs ∧
      amount (lower t) d u x ≤ n ∧ n ≤ amount (upper t) d u x := by
  simp only [booksExact _ _ _ _ _ _ _ _ _ _ ok]
  constructor
  · rintro ⟨a,v,rfl⟩
    have pairs : pairStates files watch js cs key f vs := by
      intro l m h
      exact ⟨_,v l,by rw [h]; exact v m⟩
    exact ⟨pairs,(amountRange _ _ _ _ _ _ _ pairs t d u x _).mp ⟨a,v,rfl⟩⟩
  exact fun h => (amountRange _ _ _ _ _ _ _ h.1 t d u x n).mpr h.2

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
