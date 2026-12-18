import Audit.BookDateCutsBridge
namespace Obligations.Audit.BookDateCuts
open ClaimTransfer ClaimTransfer.Future ClaimTransfer.Formality
open BookAssetCuts BookPaperCuts BookAssentCuts
open Surety (Moment)
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option quotPrecheck false

def covers (r : Reference Nat Nat) := r.covers 101 nextDeal
def effect (kind : EntryKind) (record buyer : Nat) (q : Knowledge) :=
  (facts kind record).registrationAt covers (tick buyer) q

theorem entry (kind : EntryKind) (record buyer : Nat) (q : Knowledge) :
    effect kind record buyer q = .ok .registered ↔ kind = .registered ∧ record ≤ buyer := by
  rw [effect,BookRecording.registered (facts kind record) covers 8 (tick buyer) q rfl rfl]
  have yes : covers ref = true := rfl
  have app : (EntryKind.application == EntryKind.registered) = false := rfl
  have ord : (EntryKind.orderToRegister == EntryKind.registered) = false := rfl
  cases kind <;> by_cases t : buyer < record <;>
    simp [BookRecording.selected,BookRecording.relevant,facts,yes,tick,Moment.before,List.filter,t,List.isEmpty,app,ord] <;> omega

theorem form (f : FileFacts Nat Nat) (a : Level) :
    a.satisfies f.required = true ↔
      a.satisfies (f.originalForm.getD .oral) = true ∧
      a.satisfies f.independentMinimum = true ∧ a.satisfies f.agreedForConclusion = true :=
  BookRecording.combined ..

def stageAt (f : FileFacts Nat Nat) (law : Bool) (cut asOf : Moment) :=
  compose f (resale 3) origin (upstream law) (evidence 2 6) cut asOf

def holder (f : FileFacts Nat Nat) (law : Bool) (cut asOf : Moment) :
    Except BookDateCuts.Problem (Nat × Nat × List Nat) := do
  let (_,c) ← stageAt f law cut asOf
  let s ← (c.atTime cut).mapError (fun e => Sum.inl (.account e))
  return (s.account.holder,s.account.holderBalance,s.stages.map ClaimTransfer.Stage.quantity)

def invalid := facts .registered 9 .oral

def resolved (law : Bool) (cut : Moment) (b : Option FormBarrier) : Future.Stage × Series Nat Nat Item :=
  (.identified .futureAcquisition (tick 3),
   {base := {upstream law with completeThrough := cut},
    subsequent := [⟨{nextDeal with formBarrier := b},some {}⟩]})

theorem reduce (law : Bool) (k : EntryKind) (r : Nat) :
    stageAt (facts k r) law (tick 3) (tick 7) = .ok (resolved law (tick 3) none) ∧
    stageAt (facts k r) law last last = .ok (resolved law last none) ∧
    stageAt invalid law (tick 3) last = .ok (resolved law (tick 3) (some .invalid)) ∧
    stageAt (facts k r) law (tick 3) last = .ok (resolved law (tick 3) none) ∧
    stageAt (facts k r) law (tick 8) last = .ok (resolved law (tick 8) none) ∧
    stageAt (facts k r) law (tick 9) last = .ok (resolved law (tick 9) none) ∧
    stageAt invalid law (tick 9) last = .ok (resolved law (tick 9) (some .invalid)) := by
  cases law <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem observations (law : Bool) :
    holder normal law (tick 3) (tick 5) = .error (.inl .identityEvidence) ∧
    holder normal law (tick 3) (tick 6) = .error (.inr .formEvidence) ∧
    holder normal law (tick 3) (tick 7) = .ok (5,1,[1,1]) ∧
    holder normal law last last = .ok (5,0,[1,1]) ∧
    holder invalid law (tick 3) last = .ok (4,1,[1,0]) ∧
    holder (facts .application 9) law (tick 3) last = .ok (5,1,[1,1]) := by
  obtain ⟨a,b,c,_,_⟩ := reduce law .registered 9
  have e := (reduce law .application 9).2.2.2.1
  unfold holder normal
  rw [a,b,c,e]
  cases law <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def third (f : FileFacts Nat Nat) (law : Bool) (atTime : Moment) (q : Knowledge) :
    Except BookDateCuts.Problem Effect := do
  let (_,c) ← stageAt f law atTime last
  let some step ← (c.stageFor 92 atTime).mapError (fun e => Sum.inl (.account e)) | return .noTransfer
  if !step.finding.passes then return .noTransfer
  (f.registrationAt (fun r => r.covers origin.contract step.proposal) atTime q).mapError Sum.inr

theorem publicity (law : Bool) :
    third normal law (tick 2) .unresolved = .ok .noTransfer ∧
    third normal law (tick 8) .neitherKnewNorShouldKnow = .ok .protectedThirdParty ∧
    third normal law (tick 9) .unresolved = .ok .registered ∧
    third invalid law (tick 9) .unresolved = .ok .noTransfer ∧
    third (facts .application 9) law (tick 9) .unresolved = .ok .knowledgeEvidence := by
  obtain ⟨a,b,c⟩ := (reduce law .registered 9).2.2.2.2
  have e := (reduce law .application 9).2.2.2.2.2.1
  unfold third normal
  rw [a,b,c,e]
  cases law <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookDateCuts
