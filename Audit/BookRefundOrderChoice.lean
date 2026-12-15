import Audit.BookRefundIntegration
import Audit.BookImputeTable
import Audit.BookPriorityTests
namespace Obligations.Audit.BookRefundOrder
open BookRefund PaymentAllocation
open PaymentDischargeConsistency (room)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Step where
  wire : Wire
  policy : BookPriority.Level → BookPriority.Status
  facts : BookImpute.Pair

inductive Issue where
  | scope (reason : BookPriority.Result)
  | choice (reason : BookImpute.Gap)
  | amount (reason : PaymentAllocation.Unresolved)
  deriving DecidableEq

variable (s : Step) (b x : Amounts)

def source := BookPriority.search s.policy (BookPriority.route .enrichment)

theorem applicable : source s = .chosen .obligations ↔
    s.policy .enrichment = .absent ∧ s.policy .obligations = .applicable := by
  cases h : s.policy .enrichment <;> cases g : s.policy .obligations <;>
    simp [source,BookPriority.route,BookPriority.search,h,g]

def permitted :=
  source s = .chosen .obligations ∧ ∃ o, BookImpute.choose s.facts = .ok o ∧
    o.Allows b (min s.wire.units (room o b)) x

def assign : Except Issue Amounts := do
  if source s ≠ .chosen .obligations then throw (.scope (source s))
  let o ← (BookImpute.choose s.facts).mapError Issue.choice
  let r ← (o.allocate b (min s.wire.units (room o b))).mapError Issue.amount
  return r.val

theorem assign_exact : assign s b = .ok x ↔ permitted s b x := by
  unfold permitted assign
  by_cases h : source s = .chosen .obligations
  · cases g : BookImpute.choose s.facts with
    | error e => simp [h,g,Except.mapError,bind,Except.bind,pure,Except.pure]
    | ok o =>
      simp [h,g,Except.mapError,bind,Except.bind,pure,Except.pure]
      constructor
      · cases o.allocate b (min s.wire.units (room o b)) with
        | error => intro bad; contradiction
        | ok y => intro eq; cases eq; exact y.property
      intro p
      rw [o.allocate_complete _ _ _ p]
  simp [h,throw,MonadExceptOf.throw,bind,Except.bind]

theorem split_unique (y : Amounts) (h : permitted s b x) (g : permitted s b y) : x = y :=
  Except.ok.inj (((assign_exact ..).mpr h).symm.trans ((assign_exact ..).mpr g))

def deduct := Amounts.mk (b.first - x.first) (b.second - x.second)

theorem amounts (h : permitted s b x) :
    (deduct b x).first + x.first = b.first ∧
    (deduct b x).second + x.second = b.second ∧ x.total ≤ s.wire.units := by
  obtain ⟨_,_,_,a,c,d,_⟩ := h
  unfold deduct
  dsimp only
  exact ⟨by omega,by omega,by omega⟩

end Obligations.Audit.BookRefundOrder
