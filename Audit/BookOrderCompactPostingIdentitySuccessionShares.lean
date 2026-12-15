import Audit.BookOrderCompactPostingIdentityExistence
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

inductive Debtors (P : Type) where
  | sole (debtor : P)
  | solidary (original incoming : P)
  | subsidiary (original incoming : P)
  deriving DecidableEq

structure Roles (P : Type) where
  debtors : Debtors P
  creditor : P
  deriving DecidableEq

structure Shares (P : Type) where
  source : Card P
  holder : P
  granted : Portion
  held : Nat
  retained : Nat
  extinguished : Nat

variable (s : Shares P)
def fits := s.granted.lo + s.held + s.extinguished ≤ s.granted.hi ∧
  s.granted.hi + s.retained ≤ s.source.face

def acquired : Portion :=
  ⟨s.granted.hi - s.extinguished - s.held,s.granted.hi - s.extinguished⟩
def kept : Portion := ⟨s.source.face - s.retained,s.source.face⟩
def inside (p : Portion) (i : Nat) := p.lo ≤ i ∧ i < p.hi
instance (p : Portion) (i : Nat) : Decidable (inside p i) := by unfold inside; infer_instance

def rights (i : Nat) : Option (Roles P) :=
  if inside (acquired s) i then some ⟨.sole s.source.target.debtor,s.holder⟩
  else if inside (kept s) i then some ⟨.sole s.source.target.debtor,s.source.target.creditor⟩
  else none

theorem lengths (ok : fits s) :
    (acquired s).hi - (acquired s).lo = s.held ∧
    (kept s).hi - (kept s).lo = s.retained ∧
    s.granted.lo ≤ (acquired s).lo ∧ (acquired s).hi ≤ s.granted.hi ∧
    s.granted.hi ≤ (kept s).lo := by
  simp only [fits,acquired,kept] at *
  omega

theorem exclusive (ok : fits s) (i : Nat) : ¬(inside (acquired s) i ∧ inside (kept s) i) := by
  have h := lengths s ok
  unfold inside
  omega

theorem entitled (ok : fits s) (i : Nat) (r : Roles P) :
    rights s i = some r ↔
      (inside (acquired s) i ∧ r = ⟨.sole s.source.target.debtor,s.holder⟩) ∨
      (inside (kept s) i ∧ r = ⟨.sole s.source.target.debtor,s.source.target.creditor⟩) := by
  by_cases a : inside (acquired s) i
  · have k : ¬inside (kept s) i := fun m => exclusive s ok i ⟨a,m⟩
    simp [rights,a,k,eq_comm]
  by_cases k : inside (kept s) i <;> simp [rights,a,k,eq_comm]

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
