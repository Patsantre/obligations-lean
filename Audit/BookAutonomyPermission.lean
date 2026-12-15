import Audit.BookPromiseFinal
import Obligations.GuaranteeIndependence
namespace Obligations.Audit.BookAutonomy
open IndependentGuarantee IndependentGuarantee.Independence
variable {K P : Type} [DecidableEq K] [DecidableEq P]

def aligned (g : Terms K P) (p : Permission K P) : Bool :=
  p.guarantee == g.id && p.guarantor == g.guarantor && p.beneficiary == g.beneficiary

theorem permission (z : Offset K P) (g : Terms K P) (sent day : Nat)
    (origin : z.active.originalCreditor = g.principal)
    (assigned : z.active.assignment.isNone = false) :
    (z.permissionFrom g sent day).isSome = true ↔
      g.assignedSetoff.permits z.active.id = true ∨
      ∃ p, z.agreement = some p ∧ aligned g p = true ∧
        p.scope.permits z.active.id = true ∧ p.effectiveOn ≤ day := by
  cases h : g.assignedSetoff.permits z.active.id <;> cases a : z.agreement <;>
    simp [Offset.permissionFrom,origin,assigned,h,a,aligned,bind,Option.bind]
  split <;> simp_all

end Obligations.Audit.BookAutonomy
