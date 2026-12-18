import Audit.BookAssentCutsSale
namespace Obligations.Audit.BookAssentCuts
open ClaimTransfer BookAssetCuts BookPaperCuts
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

open Admission
def persona (i : Identity) : Offer :=
  {termsFor 0 10 5 with identity := i,knewMissingFor := [1]}
def voters (limited : Bool) : Offer :=
  {termsFor 0 10 5 with
    group := .solidary [2,7,8] (if limited then some ⟨101,true,tick 0,.only [7]⟩ else none)
    assents := [⟨91,buy.move,7,⟨50,1⟩,false⟩],knewMissingFor := [7,8]}
def vote (limited : Bool) (t : Moment) :=
  ((voters limited).review t).map fun r => (r.missingAtTransfer,r.missingAtReview,r.approvalEffect)

def approval (i : Identity) := ((persona i).review last).map Review.missingAtTransfer

theorem identities :
    approval .essential = .ok [1] ∧ approval .declaredOnly = .ok [] ∧
    approval .unresolved = .error .identityEvidence ∧
    saleTitle (persona .essential) = .ok (.challengeable .statutoryApproval,4,1) ∧
    saleTitle (persona .declaredOnly) = .ok (.passed,4,1) ∧
    status (persona .declaredOnly) = .ok (0,true,false) := by
  have a : approval .essential = (BookPointClaims.identityCase .essential).map (List.map (fun p => if p = (BookAssent.deal true false .book2016).claim.debtor then buy.move.debtor else p)) := rfl
  have b : approval .declaredOnly = BookPointClaims.identityCase .declaredOnly := rfl
  have c : approval .unresolved = BookPointClaims.identityCase .unresolved := rfl
  rw [a,b,c,BookPointClaims.identity.1,BookPointClaims.identity.2.1,BookPointClaims.identity.2.2]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem approvals :
    vote false (tick 3) = .ok ([7,8],[7,8],.challengeable) ∧
    vote false last = .ok ([7,8],[8],.challengeable) ∧
    vote true (tick 3) = .ok ([7],[7],.challengeable) ∧
    vote true last = .ok ([7],[],.ordinary) ∧
    status (voters true) = .ok (0,false,false) ∧
    saleTitle (voters true) = .ok (.passed,4,1) ∧
    saleTitle (voters false) = .ok (.challengeable .statutoryApproval,4,1) := by
  have a : vote false last = BookAssent.vote false 6 := rfl
  have b : vote true last = BookAssent.vote true 6 := rfl
  rw [a,b,BookAssent.two,BookAssent.one.2.1]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def verdict (limited : Bool) (party : Nat) : Offer :=
  {voters limited with judgment := some ⟨91,buy.move,party,⟨50,2⟩⟩}

def next (c : Offer) := do
  let f ← prepare c
  (trail f).mapError Admission.Problem.core

theorem adverse :
    saleTitle (verdict false 7) = .error .adverseJudgment ∧
    saleTitle (verdict false 8) = .ok (.annulled .statutoryApproval,2,1) ∧
    next (verdict false 8) = .error (.core .notSuccessive) ∧
    next (voters false) = .ok ([1,1],5,0,finalAdvice,2) :=
  ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookAssentCuts
