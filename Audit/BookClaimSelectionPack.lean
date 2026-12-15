import Audit.BookClaimSelectionOpen
namespace Obligations.Audit.BookClaimSelectionPack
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

theorem available (le : z ≤ 29*k) (bound : w ≤ k) :
    availableAmount (some w) 0 [region k] [free k z] = w := by
  have h : k ≤ 30*k-z := by omega
  simp [availableAmount,portionUnits,region,free,Option.elim,Nat.min_eq_left h,Nat.min_eq_right bound]

variable {S E T : Type}
theorem single (le : z ≤ 29*k) (pos : 0 < w) (bound : w ≤ k)
    (write : S → Chunk → Except E S) (missing : E) (state : S) :
    postChunks write missing 2 w [region k] [free k z] state =
      write state ⟨0,z,w⟩ := by
  have h : k ≤ 30*k-z := by omega
  have ne := Nat.ne_of_gt pos
  simp [postChunks,region,free,ne,Nat.min_eq_left h,Nat.min_eq_left bound,
    bind,Except.bind,pure,Except.pure]
  cases write state ⟨0,z,w⟩ <;> rfl

theorem applyOne (le : z ≤ 29*k) (pos : 0 < w) (bound : w ≤ k)
    (entries : S → List Match) (value : S → Nat)
    (write : (a : S) → (c : Chunk) → Except E {t : S //
      c.Records (entries a) (entries t) ∧ value t = value a + c.units})
    (missing : E) (state : S) (start : value state = 0) (f : S → Except E T) :
    (packAvailable entries value write missing (some w) [region k] [free k z] state >>=
      fun packed => f packed.val) =
      (write state ⟨0,z,w⟩ >>= fun out => f out.val) := by
  simp only [packAvailable,packJournal,pure,Except.pure]
  split
  · rename_i err h
    simp only [List.length,Nat.zero_add,start,available k z w le bound] at h
    rw [single k z w le pos bound] at h
    cases e : write state ⟨0,z,w⟩ <;> simp [e,Except.map,bind,Except.bind] at h ⊢
    subst err
    rfl
  · rename_i out h
    simp only [List.length,Nat.zero_add,start,available k z w le bound] at h
    rw [single k z w le pos bound] at h
    cases e : write state ⟨0,z,w⟩ <;> simp [e,Except.map,bind,Except.bind] at h ⊢
    subst out
    rfl

end Obligations.Audit.BookClaimSelectionPack
