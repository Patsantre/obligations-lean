import Audit.SellerExecution
import Audit.AssignedReconciliation

namespace Obligations.Audit.SellerReconciliation
open SellerSetoff
open Consistency Composition RecipientPayment PaymentAllocation FundedSeries SellerDays
open EpisodeSource Damages SellerEpisode SellerSearch
open ClaimTransfer.Bargain (Attribution)
open MeasuredSearch (Query)
variable {D P I Q R : Type} {s : Sales String P I} {t : Tender s}
variable [DecidableEq D] [DecidableEq P]
variable (h : ThirdPartyClaims.History t Q R) (r : Register D String P)
variable (ev : List (Attribution String P)) (xs : FundedApplications.Input String P)
variable (d : Source String P) (duty ruble : String) (q : Query) (n : Nat)

variable (a : Request P) (reading : AssignedSetoff.Reading)
open SellerBar (facts)
variable (u : Summary) (o : AssignedSetoff.Result P) (v : String → Nat)
open AssignedReconciliation SellerExecution

noncomputable def audit (mode := AssignedSetoff.Reading.sarbash2016) :=
  (run h r ev xs d duty ruble q n a mode).map fun (_,out) =>
    inspect (facts h r xs duty ruble a mode) out

theorem links (valid : Shared h r ev xs d duty ruble q n a reading u o v)
    (report : Report) (ok : inspect (facts h r xs duty ruble a reading) o = .ok report) :
    report.original = (ThirdPartyReceipt.initial (receipt h r)).principal ∧
    report.priorPaidOrEnded = u.discharged ∧ report.setoff = o.applied ∧
    report.sumOfShares = u.seller + o.holderRemaining := by
  obtain ⟨_,_,_,_,rfl⟩ := (AssignedReconciliation.read_iff ..).mp ok
  obtain ⟨_,seller,_,kept,before,_⟩ := valid
  have computed := ((SellerJoint.exact ..).mp seller).1
  have bal := SellerSearch.conserved _ _ _ _ _ _ _ _ _ _ ((compute_iff ..).mp computed)
  unfold Summary.toSeller at bal
  refine ⟨rfl,?_,rfl,congrArg (· + o.holderRemaining) kept⟩
  change (ThirdPartyReceipt.initial (receipt h r)).principal - (o.retained + o.holderBefore) = u.discharged
  omega

theorem exact (valid : Shared h r ev xs d duty ruble q n a reading u o v)
    (z : Report) (ok : audit h r ev xs d duty ruble q n a reading = some (.ok z)) :
    z.fromBook + u.charges.total = u.toSeller + o.holderRemaining ↔
      z.grossEnds = u.discharged + o.applied + z.overlap := by
  have done := ((SellerExecution.exact ..).mp valid).1
  unfold audit at ok
  rw [done] at ok
  have checked : inspect (facts h r xs duty ruble a reading) o = .ok z := Option.some.inj ok
  have eq := (AssignedReconciliation.exact (facts h r xs duty ruble a reading) o
    ⟨valid.1.1,rfl⟩ valid.2.2.1 z checked).1
  obtain ⟨_,ended,setoff,shares⟩ := links _ _ _ _ _ _ _ _ _ _ _ _ _ _ valid z checked
  unfold Report.expected at eq
  unfold Summary.toSeller
  omega

end Obligations.Audit.SellerReconciliation
