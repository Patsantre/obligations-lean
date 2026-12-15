import Audit.BookClaimConcurrentJoint
namespace Obligations.Audit.BookClaimConcurrentPost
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

theorem frame (a : Reading) (l : Setoff.Result String)
    (h : post (file k z s law pact) a = .ok l) :
    l.asOf = day 20 ∧ l.book = {ledger k z s law pact with records := l.book.records} := by
  unfold post BookStrict.recorded AssignedSetoff.postAtBoundary at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  split at h
  · contradiction
  · split at h
    · rw [← Except.ok.inj h]
      exact ⟨rfl,rfl⟩
    · generalize e : Setoff.postAssigned (file k z s law pact).book _ (file k z s law pact).holder (file k z s law pact).cut = res at h
      cases res with
      | error err => contradiction
      | ok out =>
        have eq : out = l := Except.ok.inj h
        subst l
        exact Setoff.postAssigned_frame _ _ _ _ out e

def records := active w :: passive z w :: rows k z

theorem linked (pos : 0 < k) (le : z ≤ 29*k) (bound : w ≤ k)
    (a : Reading) (l : Setoff.Result String)
    (h : post (file k z s law pact) a = .ok l)
    (shape : l.book.records = records k z w) :
    l.asOf = day 20 ∧ outcome l.book k z w ∧
    (l.remaining main (day 20) = .ok 0 ↔ z = 29*k ∧ w = k) := by
  obtain ⟨date,b⟩ := frame k z s law pact a l h
  rw [shape] at b
  unfold Setoff.Result.remaining
  rw [date,b]
  exact ⟨rfl,joint k z w s law pact pos le bound,closure k z w s law pact pos le bound⟩

def result : Setoff.Result String :=
  ⟨day 20,combined k z k s (some false) (some false),
   [⟨"n",day 12,day 20,0,z,k,(main.contract,main.duty)⟩]⟩

theorem boundary :
    post (file 1 29 .basis (some false) (some false)) .inclusive322 = .ok (result 1 29 .basis) ∧
    (∀ t, post (file 1 29 t (some false) (some false)) .plenum54 = .ok (result 1 29 t)) := by
  exact ⟨rfl,by intro t; cases t <;> rfl⟩

end Obligations.Audit.BookClaimConcurrentPost
