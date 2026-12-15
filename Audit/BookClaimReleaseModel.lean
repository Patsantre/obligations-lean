import Audit.BookClaimReleaseRun
namespace Obligations.Audit.BookClaimReleaseModel
open BookClaimSetoff (Timing)
open BookOverdue (day)
open BookClaimBook
open BookClaimHistory (Ledger)
open BookClaimHistoryRows (ledger)
open AssignedSetoff (Reading)
open BookClaimPolicyModel (View possible)
open BookClaimBookModel (Input Result)
open BookClaimSetoffJoint (banned unresolved enabled)
open BookClaimConcurrentJoint (outcome)
open Forgiveness (Release Status fullPayment)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open BookClaimReleaseTerms BookClaimReleaseRun
open Consistency
abbrev Rules := Sum BookClaimPolicyModel.Rule Unit
abbrev Claims := Sum BookClaimPolicyModel.Claim (Bool × Bool)
abbrev Findings := Sum Nat (Status × Option Surety.Moment)

def asserts (v : View) : Rules → Claims → Findings → Prop
  | .inl r,.inl c,.inl n => BookClaimPolicyModel.derives v r c n
  | .inr _,.inr (d,i),.inr f => f = expect d i
  | _,_,_ => False

def test (o : Result) (d i : Bool) (f : Status × Option Surety.Moment) :=
  evaluate (offer d i) o.2.book (day 20) (day 20) = .ok f ∧
    ((d = true ∨ i = false) →
      (offer d i).apply o.2.book (day 20) (day 20) =
        .ok ⟨f.1,none,{o.2.book.throughDate (day 20) with releases := [.single (offer d i)]}⟩)

def meets (o : Result) : Claims → Findings → Prop
  | .inl c,.inl n => BookClaimPolicyModel.meets o c n
  | .inr (d,i),.inr f => test o d i f
  | _,_ => False

def model : Model Input Reading Rules Claims Findings Result :=
  ⟨BookClaimPolicyModel.valid,possible,asserts,meets,fun v c => match c with
    | .inl x => BookClaimPolicyModel.model.gap v x
    | .inr _ => True⟩

theorem every (v : View) (o : Result) (p : possible v o) :
    ∀ r c f, asserts v r c f → meets o c f := by
  intro r c f
  match r,c,f with
  | .inl r,.inl c,.inl n => exact BookClaimPolicyModel.every v o p r c n
  | .inr _,.inr (d,i),.inr f =>
    intro h
    change f = expect d i at h
    subst f
    exact ⟨decision v o p d i,stopped v o p d i⟩
  | .inl _,.inl _,.inr _ => intro h; contradiction
  | .inl _,.inr _,_ => intro h; contradiction
  | .inr _,.inl _,_ => intro h; contradiction
  | .inr _,.inr (_,_),.inl _ => intro h; contradiction

theorem joint : JointlyRealizable model := by
  intro v h
  obtain ⟨o,p⟩ := BookClaimPolicyModel.result v h
  exact ⟨o,p,every v o p⟩

theorem compatible : Compatible model := joint_implies_compatible _ joint

theorem closed (v : View) (o : Result) (p : possible v o) :
    (o.2.book.remaining main (day 20) (day 20) = .ok 0 ↔
      v.history.z = 29*v.history.k ∧ enabled v.history.s v.history.law v.history.pact v.reading) := by
  have rem := (BookClaimRelease.allBooks v o p).1.2.2.1
  obtain ⟨ready,used,_⟩ := BookClaimPolicyModel.facts v o p
  have pos := o.1.pos
  have le := (BookClaimSetoffCase.balances o.1).2.2.2
  rw [p.1,p.2.1] at le
  rw [p.1] at pos
  rw [rem,p.1,p.2.1,used,Except.ok.injEq]
  unfold BookClaimPolicyModel.target enabled banned
  unfold BookClaimPolicyModel.ready banned at ready
  split <;> rename_i h
  · simp [h]; omega
  · simp [h,ready.resolve_left h]; omega

theorem separation (i : Input) (a : Reading) (pos : 0 < i.k) (z : i.z = 29*i.k)
    (yes : enabled i.s i.law i.pact a) :
    ∃ o, possible ⟨i,day 20,day 20,a⟩ o ∧
      o.2.book.remaining main (day 20) (day 20) = .ok 0 ∧
      fullPayment o.2.book main (day 20) (day 20) = .ok none ∧
      test o true true (.conditionFailed,none) := by
  obtain ⟨o,p⟩ := (BookClaimPolicyModel.domain i a).mpr ⟨pos,by omega,.inr yes.2⟩
  exact ⟨o,p,(closed _ _ p).mpr ⟨z,yes⟩,(BookClaimRelease.allBooks _ _ p).1.2.1.1,
    decision _ _ p true true,stopped _ _ p true true⟩

theorem witness105 : JointlyRealizable model ∧
    ∀ i : Input, ∀ a : Reading, 0 < i.k → i.z = 29*i.k → enabled i.s i.law i.pact a →
      ∃ o, possible ⟨i,day 20,day 20,a⟩ o ∧
        o.2.book.remaining main (day 20) (day 20) = .ok 0 ∧
        fullPayment o.2.book main (day 20) (day 20) = .ok none ∧
        test o true true (.conditionFailed,none) :=
  ⟨joint,separation⟩

end Obligations.Audit.BookClaimReleaseModel
