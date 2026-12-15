import Audit.BookDispatchCutsComplete
import Audit.BookExaminationTests
namespace Obligations.Audit.BookReviewCuts
open IndependentGuarantee IndependentGuarantee.Presentation IndependentGuarantee.Examination
open Surety (Moment)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def envelope : Packet Nat Nat :=
  {guarantee := 100,demand := 17,fromParty := 3,toParty := 2,channel := .post,
   sent := ⟨30,4⟩,delivery := .received ⟨31,1⟩}

def letter (mode : Option Bool) (act : Bool) (day : Nat) : Filing Nat Nat :=
  {main := envelope,form := .signedPaper,subject := .money 7,requested := 20,ground := 11
   additions := [{envelope with sent := ⟨30,5⟩,delivery := .received ⟨day,1⟩, annexes := [⟨if act then 8 else 9,.copy,some true,[11]⟩],accompaniesRequest := mode}]}

def policy (s : Supplements) (rule : DeadlineRule) (limit : Option Nat) : Policy Nat :=
  {supplements := s,required := [{kind := 8}],deadline := rule,lastOrdinal := limit}

def base := BookDispatchCuts.casesAt .send 2
def paper (r : Filing Nat Nat) (p : Policy Nat) (days : Option Nat) : Variation.File Nat Nat :=
  {base with
    original := {base.original with presentation := p,reviewDays := days}
    caseData := {base.caseData with filings := some [r]}}

def file (mode : Option Bool) (act : Bool) (s : Supplements) (rule : DeadlineRule)
    (limit : Option Nat) (days : Option Nat) (day := 32) :=
  paper (letter mode act day) (policy s rule limit) days

def normal := file (some true) true .linked .dispatch (some 5) none
def now : Moment := ⟨33,2⟩
def decision : Examination.Entry Nat Nat := ⟨100,17,2,now,.recognized⟩

def money : Payment Nat Nat → Nat
  | .noBalance => 0
  | .underReview _ => 100
  | .outstandingAfterDeadline _ => 101
  | .payOnRecognition ⟨2,3,.perform ⟨.money 7,v⟩⟩ => v
  | _ => 102

def status (f : Variation.File Nat Nat) :=
  match examine f 17 [decision] now with
  | .ok (some r) => (r.period.first,r.period.last,money r.payment,
    match r.documentary with
    | .complete t _ => 10+t.withinDay
    | .outsidePeriod => 2
    | .defective (.missing _) => 3
    | .defective .ground => 4
    | _ => 5)
  | .error .enclosuresUnproved => (0,0,0,6)
  | _ => (0,0,0,7)

def excluded := file (some false) true .linked .dispatch (some 5) none
def disputed := file none true .linked .dispatch (some 5) none
def late := file (some true) true .linked .dispatch (some 4) none
def shortAct := file (some true) false .unresolved .dispatch (some 5) none
def byReceipt := file (some true) true .linked .receipt (some 5) none

def claim : Obligation Nat (Transfer Nat) := ⟨2,3,.perform ⟨.money 7,17⟩⟩
def review (f : Variation.File Nat Nat) :=
  examine f 17 [decision] now

def pay (f : Variation.File Nat Nat) :=
  (review f).map (fun r => r.map Report.payment)

theorem mismatch :
    excluded.claimFiling 17 now = .ok (some claim) ∧
    pay excluded = .ok (some .noBalance) ∧
    disputed.claimFiling 17 now = .ok (some claim) ∧
    pay disputed = .error .enclosuresUnproved := ⟨rfl,rfl,rfl,rfl⟩

theorem choices :
    pay normal = .ok (some (.payOnRecognition claim)) ∧
    pay late = .ok (some .noBalance) ∧ pay byReceipt = .ok (some .noBalance) ∧
    pay shortAct = .ok (some .noBalance) := ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookReviewCuts
