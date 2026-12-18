import Audit.BookAssetCutsComplete
import Audit.BookCessionPapersTests
import Audit.BookBoundaryTests
namespace Obligations.Audit.BookPaperCuts
open ClaimTransfer ClaimTransfer.Defences
open BookAssetCuts BookCessionPapers
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

abbrev Chain := Series Nat Nat (SecurityPayment.Asset Nat)
def tick (x : Nat) : Moment := ⟨49,x⟩
def nextDeal : Proposal Nat Nat :=
  {id := 92,move := ⟨101,1,4,5,tick 3⟩,route := .agreement true true}
def note (p : Proposal Nat Nat) (n : Nat) : Notice Nat Nat :=
  {deal := p.id,right := 101,sender := p.move.fromParty,addressedTo := 1,namedCreditor := p.move.toParty,
   identifiesScope := true,form := .signedPaper,sent := p.move.effective,delivery := .received (tick n)}

def dates (forward : Bool) := if forward then [tick 2,tick 8] else [tick 6,tick 4]
def chain (forward : Bool) : Chain :=
  let f := exampleFile true .ordinary
  {base := {f with notices := [note buy (if forward then 2 else 6),note nextDeal (if forward then 8 else 4)]},
   subsequent := [{proposal := nextDeal}]}

def wire (n : Nat) : ClaimTransfer.Entry Nat (Posting Nat Nat (SecurityPayment.Asset Nat)) :=
  ⟨101,900,⟨50,3⟩,.pay ⟨1,5,.money 7,n,false⟩⟩

def advice (forward : Bool) (t : Moment) :=
  ((chain forward).adviceAt t).map fun a => (a.notifiedPayee,a.missing)

def firstStep : Stage Nat Nat := ⟨buy,.passed,1,0⟩
def secondStep : Stage Nat Nat := ⟨nextDeal,.passed,1,0⟩
def finalAdvice : Advice Nat Nat := ⟨5,some 92,[],none⟩

theorem stages (b : Bool) :
    (chain b).stageFor 91 last = .ok (some firstStep) ∧
    (chain b).transfersAt last = .ok [firstStep,secondStep] ∧
    (chain b).adviceAt last = .ok finalAdvice ∧
    ((revise (chain b) [wire 1]).atTime last).map (fun s => s.account.remaining) = .ok 0 := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem letters :
    advice true (tick 5) = .ok (4,[]) ∧ advice false (tick 5) = .ok (5,[91]) ∧
    advice false (tick 6) = .ok (5,[]) ∧ advice true (tick 8) = .ok (5,[]) :=
  ⟨rfl,rfl,rfl,rfl⟩

def ground (x : Nat) : Ground Nat Nat := ⟨301,101,1,.original,2,tick x,some ⟨50,1⟩,true⟩
def later (b : Bool) : Chain :=
  let c := chain b
  {c with base := {c.base with terms := {c.base.terms with edition := .sinceJune2018}}}

theorem controls :
    assess (chain true) (ground 3) 5 last = .ok .laterGround ∧
    assess (chain false) (ground 3) 5 last = .ok .preserved ∧
    assess (chain false) (ground 4) 5 last = .ok .preserved ∧
    assess (chain false) (ground 5) 5 last = .ok .laterGround ∧
    assess (later false) (ground 4) 5 last = .error .reasonableTime :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookPaperCuts
