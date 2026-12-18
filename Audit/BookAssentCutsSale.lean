import Audit.BookAssentCutsFile
namespace Obligations.Audit.BookAssentCuts
open ClaimTransfer BookAssetCuts BookPaperCuts
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable (n old new : Nat)
def status (c : Offer) :=
  (c.review last).map fun r =>
    (r.unpaidAdvance,r.covenantBroken,r.approvalsAndCovenantsMet)

def actual (broken : Bool) :=
  let f := (chain true).base
  {f with proposal := {f.proposal with outstandingCondition := broken}}

theorem build :
    prepare (termsFor n old new) = .ok (actual (decide (n-(old+new)>0))) := by rfl

theorem passed :
    saleTitle (termsFor n old new) = .ok (.passed,4,1) := by
  rw [saleTitle,build]
  cases decide (n-(old+new)>0) <;> rfl

theorem review :
    (termsFor n old new).review last =
      .ok ⟨false,[],[],[],.ordinary,decide (n-(old+new)>0),n-(old+new)⟩ := rfl

theorem compliance :
    ((termsFor n old new).review last).map Admission.Review.approvalsAndCovenantsMet = .ok true ↔
      n ≤ old+new := by
  rw [review]
  simp [Except.map,BookPointClaims.requirements]
  omega

def project (f : Offer) := do
  let r ← f.review last
  let t ← saleTitle f
  return (r.unpaidAdvance,r.covenantBroken,t.1,t.2.1)

theorem compare :
    (project (termsFor n old new)).map (fun p => (p.1,p.2.1,p.2.2.1)) =
      (BookAssent.read (BookAssent.exampleCase true false .book2016 n old new)).map
        (fun p => (p.1,p.2.1,p.2.2.1)) := by
  rw [BookAssent.rule,project,review,passed]
  rfl

theorem downstream (f : Dossier) (h : prepare (termsFor n old new) = .ok f) :
    trail f = .ok ([1,1],5,0,finalAdvice,2) ∧
    ClaimTransfer.Defences.assess (after f) (ground 3) 5 last = .ok .laterGround := by
  rw [build] at h
  cases h
  cases decide (n-(old+new)>0) <;> exact ⟨rfl,rfl⟩

end Obligations.Audit.BookAssentCuts
