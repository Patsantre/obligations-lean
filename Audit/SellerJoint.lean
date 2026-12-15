import Audit.SellerSearch

namespace Obligations.Audit.SellerJoint
open Consistency Composition RecipientPayment PaymentAllocation FundedSeries SellerDays
open EpisodeSource Damages SellerEpisode SellerSearch
open ClaimTransfer.Bargain (Attribution)
open Repeated.AwardsLedger (Snapshot view)
open MeasuredSearch (Query)
variable {D K P I Q R : Type} {s : Sales K P I} {t : Tender s}
variable [DecidableEq D] [DecidableEq K] [DecidableEq P]
variable (h : ThirdPartyClaims.History t Q R) (r : Register D K P)
variable (ev : List (Attribution K P)) (xs : FundedApplications.Input K P)
variable (d : Source K P) (duty ruble : K) (q : Query) (n : Nat)
variable (u : Summary) (v : K → Nat)

def Realized :=
  let src := source h r xs d
  let req := q.request
  clock r q ∧ ∃ (ok : Ready h r), ∃ f snap rows price z,
    Qualified src req f (liability src req) ∧
    ResidualArchive.load src.hearing (tariff src req) f req = .ok (snap,rows) ∧
    ResidualInterest.Priced (view src.hearing snap) snap.ledger.file (interest src req) price ∧
    let m := SellerEpisode.model h r ev xs d duty ruble req f snap rows price n z
    let a := (view src.hearing snap).assessment
    m.admissible a ∧ ∃ out, Witness m a out ∧ out.1.assigned = v ∧
      summary (out.2.1.1.journal rows) (out.1.views (last h r ok)).state = u ∧
      SanctionDates.fits req.observed q.limits u.charges

theorem exact :
    Realized h r ev xs d duty ruble q n u v ↔
      compute h r ev xs d duty ruble q n = some u ∧
      FundedJoint.Supports h r ev (cutoff h r) (input r xs) v := by
  rw [compute_iff]
  let src := source h r xs d
  have same (snap : Snapshot K P) (c : clock r q)
      (cut : snap.cut = q.request.cut) (known : snap.known = q.request.known) :
      left xs (view src.hearing snap).assessment = input r xs := by
    change Assessment.mk xs snap.cut snap.known () = _
    rw [cut,known,c.1,c.2]; rfl
  constructor
  · rintro ⟨c,ok,f,snap,rows,price,z,qualified,load,rated,valid,out,w,chosen,eq,fit⟩
    have link := ResidualArchive.loaded _ _ _ _ _ _ load
    have cert := ((Composition.witness_iff ..).mp w).1
    have legal := valid.2.1
    have time := same snap c link.cut link.known
    rw [time] at cert legal
    have charges : out.2.1.1.journal rows = u.charges := congrArg Summary.charges eq
    refine ⟨⟨⟨c,f,snap,rows,price,z,qualified,load,rated,valid,out,w,charges,fit⟩,
      ok,out.1,cert,?_⟩,(FundedJoint.assignments _ _ _ _ _ legal.1 v).mp ⟨out.1,cert,chosen⟩⟩
    rw [← charges]
    exact eq
  · rintro ⟨⟨⟨c,f,snap,rows,price,z,qualified,load,rated,valid,out,w,charges,fit⟩,
      ok,prior,cert,eq⟩,support⟩
    have link := ResidualArchive.loaded _ _ _ _ _ _ load
    have time := same snap c link.cut link.known
    have legal := valid.2.1
    rw [time] at legal
    obtain ⟨o,proof,selected⟩ := (FundedJoint.assignments _ _ _ _ _ legal.1 v).mpr support
    have fixed := (FundedJoint.unique_views _ _ _ _ _ legal o prior proof cert).2.1
    have rightProof := ((Composition.witness_iff ..).mp w).2.1
    rw [← time] at proof
    have agree := SellerEpisode.agree_on h r ev xs d duty ruble q.request f snap rows price n z
      _ valid o out.2 proof rightProof
    refine ⟨c,ok,f,snap,rows,price,z,qualified,load,rated,valid,(o,out.2),
      (Composition.witness_iff ..).mpr ⟨proof,rightProof,agree⟩,selected,?_,fit⟩
    dsimp only
    rw [charges,fixed]
    exact eq

theorem common :
    compute h r ev xs d duty ruble q n = some u ↔
      ∃ choice, Realized h r ev xs d duty ruble q n u choice := by
  constructor
  · intro computed
    have total := (compute_iff ..).mp computed
    have valid := (statement ..).mp total.1
    exact ⟨_,(exact ..).mpr ⟨computed,FundedJoint.supported _ _ _ _ _ valid.2.2.1.1⟩⟩
  · rintro ⟨v,proof⟩
    exact ((exact ..).mp proof).1

end Obligations.Audit.SellerJoint
