import Audit.BookPointClaimsTerms
import Obligations.AssignmentWarrantyRemedies
namespace Obligations.Audit.BookCessionRisk
open ClaimTransfer
open Surety (Moment)
open ClaimTransfer.Warranty
variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem noCover (c : Case K P I) (t u : Moment) (paid others : List K)
    (demand : Surety.DemandFacts) (hearing : Option (Surety.Hearing K P))
    (findings : List (Priority.DebtorFinding K P)) :
    c.suretyPrincipal none t u paid demand hearing others findings = .ok none := rfl

theorem clean (c : Case K P I) (r : Review K) (d : Remedies K P I)
    (t u : Moment) (reviewed : c.review t u = .ok r) (clear : r.breaches = [])
    (deal : d.deal = c.deal) (ver : d.version = c.version) (key : d.right = c.right)
    (seller : d.seller = c.book.contract.assignor) (buyer : d.buyer = c.book.contract.assignee)
    (settled : (d.visibleRestorations u).any (fun row =>
      row.right == c.right && !t.before row.time && row.event.units != 0) = false) :
    c.recovery d t u = .ok ⟨c.book.contract.basis.unit,0,d.currency,0⟩ ∧
    c.suretyPrincipal none t u = .ok none := by
  refine ⟨?_,rfl⟩
  simp [Case.recovery,deal,ver,key,seller,buyer,reviewed,clear,settled,bind,Except.bind,pure,Except.pure,List.isEmpty]

end Obligations.Audit.BookCessionRisk
