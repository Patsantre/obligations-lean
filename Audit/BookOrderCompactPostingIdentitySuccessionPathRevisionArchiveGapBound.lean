import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveContinuity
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
variable (old new : Snapshot P) (kind : DebtId → ClaimTransfer.Character) (docs : List (Deed P))

def limit (k : DebtId) : List (Card P) → Nat
  | [] => 0
  | c :: cs => if code c.target = k then max c.face (limit k cs) else limit k cs

theorem upper (k : DebtId) (cs : List (Card P)) (c : Card P)
    (m : c ∈ cs) (e : code c.target = k) : c.face ≤ limit k cs := by
  induction cs with
  | nil => contradiction
  | cons x xs ih =>
    rw [limit]
    rcases List.mem_cons.mp m with rfl|u
    · rw [if_pos e]; omega
    have := ih u
    split <;> omega

def ceiling (d : Deed P) :=
  max (limit (key d) (obligations old)) (limit (key d) (obligations new))

theorem seenBound (z : Snapshot P) (h : histories kind docs z)
    (d : Deed P) (m : d ∈ docs) (o : observed z d) :
    (scope d).hi ≤ limit (key d) (obligations z) := by
  obtain ⟨_,_,all⟩ := h
  obtain ⟨t,c,u,e⟩ := o
  obtain ⟨⟨a,_,ds,k,v⟩,_⟩ := all c u
  have mem : d ∈ visible z.input.seen (groupFor kind docs c) :=
    List.mem_filter.mpr ⟨(grouped ..).mpr ⟨m,e.symm⟩,by simp [t]⟩
  have b : (scope d).hi ≤ c.face := fitsCard _ _ _ _ _ _ v d ((sameMembers _ _ k d).mpr mem)
  exact Nat.le_trans b (upper _ _ _ u e)

theorem historyBound (cov : covered old new docs) (l : histories kind docs old)
    (r : histories kind docs new) (d : Deed P) (m : d ∈ docs)
    (activeNow : new.input.seen.before (date d) = false) :
    (scope d).hi ≤ ceiling old new d := by
  unfold ceiling
  rcases cov d m activeNow with u|u
  · have := seenBound _ _ _ l d m u; omega
  have := seenBound _ _ _ r d m u; omega

def place (x : Portion) : Deed P → Deed P
  | .assign k p terms _ => .assign k p terms x
  | .assume a facts t _ => .assume a facts t x
  | .jointSale j => .jointSale {j with part := x}
  | .substitute j a facts t _ => .substitute j a facts t x

theorem placed (x : Portion) (d : Deed P) :
    scope (place x d) = x ∧ date (place x d) = date d ∧ key (place x d) = key d := by
  cases d <;> exact ⟨rfl,rfl,rfl⟩

end Gap
end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
