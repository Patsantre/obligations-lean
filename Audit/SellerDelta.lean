import Audit.AssignedDelta
import Audit.AssignedGrowth
import Audit.SellerReconciliation

namespace Obligations.Audit.SellerDelta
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

theorem reconcile (valid : Shared h r ev xs d duty ruble q n a reading u o v)
    (z : Report) (ok : SellerReconciliation.audit h r ev xs d duty ruble q n a reading = some (.ok z)) :
    let f := facts h r xs duty ruble a reading
    ∃ dutyBefore c, AssignedExecution.restored f dutyBefore ∧ AssignedCoverage.history f o = .ok c ∧
      let audit := AssignedDelta.report f o dutyBefore c
      z.fromBook + u.charges.total + audit.outsideJournal =
        u.toSeller + o.holderRemaining + audit.uncredited ∧
      (z.fromBook + u.charges.total = u.toSeller + o.holderRemaining ↔
        audit.outsideJournal = audit.uncredited) := by
  intro f
  have done := ((SellerExecution.exact ..).mp valid).1
  unfold SellerReconciliation.audit at ok
  rw [done] at ok
  have checked : inspect f o = .ok z := Option.some.inj ok
  obtain ⟨m,c,read,hist,rfl⟩ := (AssignedReconciliation.read_iff ..).mp checked
  obtain ⟨before,restored,_⟩ := AssignedGrowth.reconcile f o ⟨valid.1.1,rfl⟩ valid.2.2.1 m read c hist
  have bal := (AssignedDelta.reconcile f o before c ⟨valid.1.1,rfl⟩ valid.2.2.1 restored hist m read).1
  have kept := valid.2.2.2.1
  rw [kept] at bal
  refine ⟨before,c,restored,hist,?_⟩
  let audit := AssignedDelta.report f o before c
  change m + u.charges.total + audit.outsideJournal = u.toSeller + o.holderRemaining + audit.uncredited ∧
    (m + u.charges.total = u.toSeller + o.holderRemaining ↔ audit.outsideJournal = audit.uncredited)
  change m + audit.outsideJournal = u.seller + o.holderRemaining + audit.uncredited at bal
  unfold Summary.toSeller
  exact ⟨by omega,by omega⟩

end Obligations.Audit.SellerDelta
