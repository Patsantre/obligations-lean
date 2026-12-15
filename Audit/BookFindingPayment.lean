import Audit.BookFindingTrace
namespace Obligations.Audit.BookFinding
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open IndependentGuarantee.Variation
open IndependentGuarantee.Presentation (Filing)
variable {Key Party : Type} [DecidableEq Key] [DecidableEq Party]

theorem exposure_eq (book : Recovery Party Key) (id : Key) {xs ys : Causes}
    (h : equalCauses xs ys) (proper : Option Nat) :
    exposure book id xs proper = exposure book id ys proper := by
  funext throughTime
  conv => lhs; whnf
  conv => rhs; whnf
  simp only [any_eq h]

end Obligations.Audit.BookFinding
