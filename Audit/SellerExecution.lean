import Audit.SellerBar
import Audit.AssignedExecution

namespace Obligations.Audit.SellerExecution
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

def Shared :=
  fresh h r d a ∧ SellerJoint.Realized h r ev xs d duty ruble q n u v ∧
  AssignedExecution.shared (facts h r xs duty ruble a reading) o ∧
  o.retained = u.seller ∧ o.holderBefore = u.successor ∧
  u.toSeller + o.holderRemaining + o.ledger.applied a.notice.id + u.discharged =
    (ThirdPartyReceipt.initial (receipt h r)).principal + u.charges.total

theorem exact :
    Shared h r ev xs d duty ruble q n a reading u o v ↔
      run h r ev xs d duty ruble q n a reading = some (u,o) ∧
      FundedJoint.Supports h r ev (cutoff h r) (input r xs) v := by
  constructor
  · rintro ⟨f,seller,special,_⟩
    obtain ⟨c,ok⟩ := (SellerJoint.exact ..).mp seller
    have posted := (AssignedExecution.exact (facts h r xs duty ruble a reading) o ⟨f.1,rfl⟩).mp special
    exact ⟨(accepted ..).mpr ⟨f,c,posted⟩,ok⟩
  · rintro ⟨done,ok⟩
    obtain ⟨f,c,p⟩ := (accepted ..).mp done
    obtain ⟨_,_,_,_,kept,before,_⟩ := (common ..).mp done
    exact ⟨f,(SellerJoint.exact ..).mpr ⟨c,ok⟩,
      (AssignedExecution.exact (facts h r xs duty ruble a reading) o ⟨f.1,rfl⟩).mpr p,
      kept,before,conserved _ _ _ _ _ _ _ _ _ _ _ _ _ done⟩

theorem common_result :
    run h r ev xs d duty ruble q n a reading = some (u,o) ↔
      ∃ choice, Shared h r ev xs d duty ruble q n a reading u o choice := by
  constructor
  · intro done
    obtain ⟨choice,_,seller,_⟩ := (common ..).mp done
    exact ⟨choice,(exact ..).mpr ⟨done,((SellerJoint.exact ..).mp seller).2⟩⟩
  · rintro ⟨choice,all⟩
    exact ((exact ..).mp all).1

theorem readings (second : AssignedSetoff.Reading) (u' : Summary) (o' : AssignedSetoff.Result P)
    (one : run h r ev xs d duty ruble q n a reading = some (u,o))
    (two : run h r ev xs d duty ruble q n a second = some (u',o')) :
    u = u' ∧ o.ledger.asOf = o'.ledger.asOf ∧
    o'.ledger.book = {o.ledger.book with records := o'.ledger.book.records} ∧
    ∀ choice, Shared h r ev xs d duty ruble q n a reading u o choice ↔
      Shared h r ev xs d duty ruble q n a second u' o' choice := by
  obtain ⟨_,_,_,first,_⟩ := (common_result ..).mp one
  obtain ⟨_,_,_,other,_⟩ := (common_result ..).mp two
  obtain ⟨date,b⟩ := AssignedExecution.readings _ _ (second,a.early) o' first other
  refine ⟨(SellerSetoff.readings _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ one two).1,date,b,?_⟩
  intro choice
  simp only [exact,one,two,true_and]

end Obligations.Audit.SellerExecution
