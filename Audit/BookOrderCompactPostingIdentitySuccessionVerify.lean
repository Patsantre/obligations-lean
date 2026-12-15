import Audit.BookOrderCompactPostingIdentitySuccessionAvailable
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
variable (reg : Register P) (z : Snapshot P) (r : Setoff.Result P) (q : Demand P)

def live := r.remaining q.span.target q.span.cut (.part (segment q.span q.span.size))

def baseSupports :=
  ∃ m v, reg (address q) = some m ∧ derived q.span.cut z.input.seen m v ∧
    v.source ∈ obligations z ∧ v.source.target = q.span.target ∧
    0 < q.span.size ∧ q.span.lo + q.span.size ≤ v.source.face ∧ authorized q v ∧
    live r q = .ok q.span.size

def baseVerify : Except Issue Bool := do
  let some m := reg (address q) | .error (.missing (address q))
  let v ← compute q.span.cut z.input.seen m
  if !(decide (v.source ∈ obligations z ∧ v.source.target = q.span.target ∧
      0 < q.span.size ∧ q.span.lo + q.span.size ≤ v.source.face) && checkRoles q v) then return false
  let k ← (live r q).mapError Issue.ledger
  return decide (k = q.span.size)

theorem baseVerify_exact : baseVerify reg z r q = .ok true ↔ baseSupports reg z r q := by
  simp only [baseSupports,← compute_exact]
  cases e : reg (address q) with
  | none => simp [baseVerify,e]
  | some m =>
    cases h : compute q.span.cut z.input.seen m with
    | error err => simp [baseVerify,e,h,bind,Except.bind]
    | ok v =>
      cases k : live r q <;>
        simp [baseVerify,e,h,bind,Except.bind,pure,Except.pure,Except.mapError,k,roles_exact,
          and_assoc] <;> split <;> simp_all [and_assoc,roles_exact]
      · rename_i k
        intro a b c d f
        rw [(roles_exact ..).mpr f] at k
        simp [a,b,d,Nat.ne_of_gt c] at k
        omega
      · omega

def supports := baseSupports reg z r q ∧ available reg r q

def verify : Except Issue Bool := do
  let ok ← baseVerify reg z r q
  if ok then inspectScope reg r q else return false

theorem verify_exact : verify reg z r q = .ok true ↔ supports reg z r q := by
  rw [supports,← baseVerify_exact,← inspectScope_exact]
  cases h : baseVerify reg z r q with
  | error e => simp [verify,h,bind,Except.bind]
  | ok b => cases b <;> simp [verify,h,bind,Except.bind,pure,Except.pure]

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
