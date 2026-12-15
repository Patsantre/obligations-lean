import Audit.BookClaimPolicyTests
namespace Obligations.Audit.BookClaimPolicyModel
open BookClaimSetoff (Timing basisDay)
open BookClaimSetoffCase (data link u balances)
open BookClaimMixedTests (r)
open BookClaimRationalOrder (Trial)
open BookClaimCessionTests (buyer)
open BookOverdue (day)
open BookPointLinks (Receipt)
open BookClaimOpening (Key source)
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open BookClaimBook BookClaimHistory
open Discharge
open Subsidiary (Portion)
open BookClaimHistoryRun BookClaimHistoryRows BookClaimHistoryRead BookClaimHistoryPosition
open Delay (Side)
open BookClaimHistoryCalc PortionPartitionConsistency
open BookClaimHistoryCover
open Delay (Case Entry)
open Surety (Moment)
open BookClaimCredits BookClaimCreditsPosition
open BookClaimCreditsDates
open BookClaimCreditsEvents
open BookClaimCreditsRead
open BookClaimConcurrent
open BookClaimConcurrentRun
open BookClaimConcurrentBook
open BookClaimConcurrentCalendar
variable (k z w : Nat)
open BookClaimConcurrentEvents
open BookClaimConcurrentOrder
variable (s : Timing) (law pact : Option Bool)
open BookClaimConcurrentPayment
open BookClaimConcurrentJoint
open BookClaimConcurrentPost
open Setoff (Chunk Match)
open BookClaimSelection
open BookClaimSelectionOpen
open Setoff (portionUnits availableAmount postChunks packJournal packAvailable Stage Working)
open BookClaimSelectionPack
open BookClaimSelectionStage
open BookClaimSelectionWrite
open Setoff (Notice)
open BookClaimSelectionNotice
open BookClaimSelectionReplay
open BookClaimSetoffJoint (enabled)
open BookClaimSelectionPost
open BookClaimBookCheck
open BookClaimSelectionDay

open BookClaimSetoffJoint (banned unresolved)
open BookClaimBookModel (Input Result realizable)
open BookClaimBookParts (late exactLine)
open Consistency
abbrev View := Assessment Input Reading
def ready (i : Input) (a : Reading) :=
  banned i.s i.law i.pact a ∨ ¬ unresolved i.law i.pact
def valid (v : View) :=
  v.cut = day 20 ∧ v.knownThrough = day 20 ∧ 0 < v.history.k ∧
  v.history.z ≤ v.history.k*29 ∧ ready v.history v.reading
def possible (v : View) (o : Result) :=
  let i := v.history
  let x := file i.k i.z i.s i.law i.pact
  o.1.k = i.k ∧ o.1.z = i.z ∧ post x v.reading = .ok o.2 ∧ BookStrict.lawful x o.2

def target (i : Input) (a : Reading) :=
  if a = .sarbash2016 ∨ (a = .inclusive322 ∧ i.s = .maturity) ∨
        i.law = some true ∨ i.pact = some true then 0 else i.k

theorem observation (i : Input) (a : Reading) (pos : 0 < i.k) (le : i.z ≤ i.k*29) :
    readBack i.k i.z i.s i.law i.pact a = some (target i a,true) ↔ ready i a := by
  rw [BookClaimPolicyTests.agree _ _ _ _ _ pos (by omega) a, BookClaimSetoff.verify,
      BookClaimSetoff.decision]
  unfold ready banned unresolved target
  split
  · rename_i h; simp [h]
  · rename_i h; split <;> rename_i g <;> simp [h,g]

theorem result (v : View) (h : valid v) : ∃ o, possible v o := by
  let i := v.history
  let t : Trial data := ⟨i.k,i.z,[late i.k i.z],h.2.2.1,realizable _ _ h.2.2.2.1⟩
  have obs := (observation i v.reading h.2.2.1 h.2.2.2.1).mpr h.2.2.2.2
  unfold readBack at obs
  cases e : post (file i.k i.z i.s i.law i.pact) v.reading with
  | error _ => rw [e] at obs; contradiction
  | ok out => exact ⟨(t,out),rfl,rfl,e,BookClaimBook.preserved _ _ _ _ _ _ _ e⟩

theorem facts (v : View) (o : Result) (p : possible v o) :
    ready v.history v.reading ∧ o.2.applied "n" = target v.history v.reading ∧
      check o.1.k o.1.z (o.2.applied "n") o.2 = true := by
  obtain ⟨a,b,e,_⟩ := p
  have pos : 0 < v.history.k := by rw [← a]; exact o.1.pos
  have le := (balances o.1).2.2.2
  rw [a,b] at le
  have obs := BookClaimPolicyTests.agree _ _ v.history.s v.history.law v.history.pact pos
    (show v.history.z ≤ 29*v.history.k by omega) v.reading
  unfold agreement readBack at obs
  rw [e,BookClaimSetoff.verify,BookClaimSetoff.decision] at obs
  rw [a,b]
  unfold ready banned unresolved target
  split at obs
  · rename_i h
    simp [h,Except.toOption] at obs ⊢
    exact obs
  · rename_i h
    split at obs
    · simp [Except.toOption] at obs
    · rename_i g
      simp [h,g,Except.toOption] at obs ⊢
      exact obs

inductive Rule where | payment | timing | transfer | journal
inductive Claim where | old | applied | buyer | verified

def derives (v : View) : Rule → Claim → Nat → Prop
  | .payment,.old,n => n = 0
  | .timing,.applied,n => n = target v.history v.reading
  | .transfer,.buyer,n => n = 30*v.history.k-v.history.z-target v.history v.reading
  | .journal,.verified,n => n = 1
  | _,_,_ => False

def meets (o : Result) : Claim → Nat → Prop
  | .old,n => o.1.last.held.first + o.1.last.held.second = n
  | .applied,n => o.2.applied "n" = n
  | .buyer,n => o.1.last.acquired-o.2.applied "n" = n ∧
      o.2.remaining main (day 20) (.part ⟨0,30*o.1.k⟩) = .ok n
  | .verified,n => (check o.1.k o.1.z (o.2.applied "n") o.2).toNat = n

def model : Model Input Reading Rule Claim Nat Result :=
  ⟨valid,possible,derives,meets,fun _ c => c = .buyer ∨ c = .applied⟩

theorem every (v : View) (o : Result) (p : possible v o) :
    ∀ r c n, derives v r c n → meets o c n := by
  obtain ⟨_,used,checked⟩ := facts v o p
  obtain ⟨x,y,amt,_⟩ := balances o.1
  have a := p.1
  have b := p.2.1
  have left : o.2.remaining main (day 20) (.part ⟨0,30*o.1.k⟩) =
      .ok (30*o.1.k-o.1.z-o.2.applied "n") := by
    simp only [check,Bool.and_eq_true] at checked
    have rem := checked.1.1.1.1.1.2
    cases h : o.2.remaining main (day 20) (.part ⟨0,30*o.1.k⟩) <;>
      simp [h,Except.toOption] at rem ⊢
    exact rem
  intro r c n
  cases r <;> cases c <;> simp only [derives,meets] <;> intro h <;> try contradiction
  · omega
  · exact used.trans h.symm
  · rw [left,Except.ok.injEq]; constructor <;> omega
  · rw [checked,h]; rfl

theorem joint : JointlyRealizable model := by
  intro v h
  obtain ⟨o,p⟩ := result v h
  exact ⟨o,p,every v o p⟩

theorem compatible : Compatible model := joint_implies_compatible _ joint

theorem domain (i : Input) (a : Reading) :
    (∃ o, possible ⟨i,day 20,day 20,a⟩ o) ↔ 0 < i.k ∧ i.z ≤ i.k*29 ∧ ready i a := by
  constructor
  · rintro ⟨o,p⟩
    have x : o.1.k = i.k := p.1
    have y : o.1.z = i.z := p.2.1
    refine ⟨?_,?_,(facts _ _ p).1⟩
    · rw [← x]; exact o.1.pos
    · rw [← x,← y]; exact (balances o.1).2.2.2
  · exact fun h => result _ ⟨rfl,rfl,h⟩

theorem unique (v : View) (o r : Result) (p : possible v o) (q : possible v r) : o = r := by
  have bk : o.2 = r.2 := Except.ok.inj (p.2.2.1.symm.trans q.2.2.1)
  have k := p.1.trans q.1.symm
  have z := p.2.1.trans q.2.1.symm
  have ys : o.1.ys = r.1.ys := by rw [exactLine,exactLine,k,z]
  rcases o with ⟨⟨a,b,c,_,_⟩,x⟩
  rcases r with ⟨⟨d,e,f,_,_⟩,y⟩
  dsimp only at k z ys bk
  subst d e f y
  rfl

end Obligations.Audit.BookClaimPolicyModel
