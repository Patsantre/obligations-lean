import Audit.BookOrderCompactPostingIdentitySuccessionDates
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
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable (old new : Snapshot P)


variable (reg : Register P) (prior revised : List (Demand P))

theorem recordedAt (a : State) (ok : reconciles reg (checkpoints reg) old prior a)
    (q : Demand P) (h : q ∈ prior) (c : ClaimTransfer.Principal P)
    (file : reg (address q) = some (.creditor c)) (t : Moment)
    (m : t ∈ instants c) (e : c.chain.base.includesMove t = true)
    (b : q.span.cut.before t = false) (v : Frame P)
    (run : compute t old.input.seen (.creditor c) = .ok v)
    (i : Nat) (u : i < v.source.face) (gone : v.parties i = none) :
    a (code v.source.target) t i :=
  ok.2.1 (atCut q t) (onDate c reg q _ h t file m e b) _ file v
    ((compute_exact ..).mp run) i u gone

variable [DecidableEq (Source files)]
def timeline := searchAt files watch eqs js qs es old new reg prior revised (checkpoints reg)

theorem timeline105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (f : Source files → String) (xs : List Adjustment) :
    (∃ fs, timeline files watch eqs js qs es old new reg prior revised = .ok (some (xs,fs)) ∧ f ∈ fs) ↔
      matched files watch eqs js qs es old new reg prior revised (checkpoints reg) f xs :=
  at105 _ _ _ _ _ _ _ _ _ _ _ _ cj cq ce f xs

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
