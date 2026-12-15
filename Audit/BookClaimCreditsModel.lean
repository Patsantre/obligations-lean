import Audit.BookClaimCreditsFull
namespace Obligations.Audit.BookClaimCreditsModel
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

open BookClaimBookModel BookClaimBookDates Consistency BookClaimCreditsParts
open BookClaimCreditsFull (settled reconcileAmounts)
open BookClaimHistoryModel (checked actual)
open Forgiveness (fullPayment)

def postedFacts (v : View) (o : Result) :=
  paid o.2.book v.history.k v.history.z ∧
  reconcileAmounts v.history.k v.history.z (value o .spare) ∧
  BookClaimBookCheck.check v.history.k v.history.z 0 o.2 = true

theorem verify (v : View) (o : Result) (p : possible v o) :
    postedFacts v o ∧ settled o.2.book := by
  obtain ⟨a,b,h,_⟩ := p
  rw [strict] at h
  have pos : 0 < v.history.k := a ▸ o.1.pos
  have le : v.history.z ≤ 29*v.history.k := by have := (balances o.1).2.2.2; omega
  have sums : reconcileAmounts v.history.k v.history.z (value o .spare) := by
    rw [← a,← b]
    exact BookClaimCreditsFull.funds o.1 o.2
  unfold postedFacts
  refine ⟨⟨?_,sums,?_⟩,?_⟩ <;> rw [← Except.ok.inj h]
  · exact exactCredits _ _ v.history.s v.history.law v.history.pact pos le
  · exact BookClaimCreditsAgreement.passed _ _ v.history.s v.history.law v.history.pact pos le
  · exact BookClaimCreditsFull.dates _ _ v.history.s v.history.law v.history.pact pos le

inductive Account where | debt | sale
abbrev Rules := Sum Rule Unit
abbrev Claims := Sum Claim Account
abbrev Facts := Sum Finding (Option Moment)

def asserts (v : View) : Rules → Claims → Facts → Prop
  | .inl n,.inl c,.inl f => derives v n c f
  | .inr _,.inr .debt,.inr t => t = none
  | .inr _,.inr .sale,.inr t => t = some (day 12)
  | _,_,_ => False

def meets (o : Result) : Claims → Facts → Prop
  | .inl c,.inl f => satisfies o c f
  | .inr .debt,.inr t => fullPayment o.2.book main (day 20) (day 20) = .ok t
  | .inr .sale,.inr t => fullPayment o.2.book price (day 20) (day 20) = .ok t
  | _,_ => False

def extended : Model Input Unit Rules Claims Facts Result :=
  ⟨BookClaimBookModel.valid,fun v o => possible v o ∧ checked v o ∧ postedFacts v o,
    asserts,meets,fun v c => match c with
      | .inl x => BookClaimBookModel.model.gap v x
      | .inr a => a = .debt⟩

theorem allRules (v : View) (o : Result) (p : possible v o) :
    ∀ r c f, asserts v r c f → meets o c f := by
  obtain ⟨x,y⟩ := (verify v o p).2
  intro n c f
  match n,c,f with
  | .inl n,.inl c,.inl f => exact every v o p n c f
  | .inr _,.inr .debt,.inr t => intro h; change t = none at h; subst t; exact x
  | .inr _,.inr .sale,.inr t => intro h; change t = some (day 12) at h; subst t; exact y
  | .inl _,.inl _,.inr _ => intro h; contradiction
  | .inl _,.inr _,_ => intro h; contradiction
  | .inr _,.inl _,_ => intro h; contradiction
  | .inr _,.inr a,.inl _ => cases a <;> intro h <;> contradiction

theorem joint : JointlyRealizable extended := by
  intro v h
  obtain ⟨o,p⟩ := existsResult v h
  exact ⟨o,⟨p,actual v o p,(verify v o p).1⟩,allRules v o p⟩

theorem compatible : Compatible extended := joint_implies_compatible _ joint

theorem uniqueResult (v : View) (o r : Result) (a : extended.possible v o)
    (b : extended.possible v r) : o = r :=
  BookClaimBookModel.unique v o r a.1 b.1

theorem domain (i : Input) :
    (∃ o, extended.possible ⟨i,day 20,day 20,()⟩ o) ↔ 0 < i.k ∧ i.z ≤ i.k*29 := by
  rw [← exactDomain]
  exact ⟨fun ⟨o,h⟩ => ⟨o,h.1⟩,fun ⟨o,p⟩ => ⟨o,p,actual _ o p,(verify _ o p).1⟩⟩

end Obligations.Audit.BookClaimCreditsModel
