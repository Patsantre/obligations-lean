import Audit.BookBalanceCutsFile
namespace Obligations.Audit.BookBalanceCuts
open Damages BookLossCuts CourtInterestSettlement
open Surety (Moment)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option quotPrecheck false

open PerformanceAfterLiability
open Damages.IndividualDelivery
open BookEarliest (valid first)
def low (t : Nat) (other : Bool) := day (if other then t else 21)
def high (t : Nat) (other : Bool) := day (if other then t else 24)
def canLead (t : Nat) (x : Bool) :=
  ∃ v, valid [false,true] (low t) (high t) v ∧ first [false,true] v x

theorem priority (t : Nat) (x : Bool) :
    canLead t x ↔ if x then t ≤ 24 else 21 ≤ t := by
  have proper : ∀ i ∈ [false,true], BookEarliest.le (low t i) (high t i) := by
    intro i _
    cases i <;> simp [BookEarliest.le,low,high,day,Moment.before]
  rw [canLead,← BookEarliest.exact _ _ _ _ proper,mem_creationCandidates]
  have all (p : Bool → Prop) : (∀ y, p y) ↔ p false ∧ p true := by
    exact ⟨fun h => ⟨h false,h true⟩,fun h y => by cases y; exact h.1; exact h.2⟩
  cases x <;> simp [low,high,day,Moment.before,all]

theorem overlap (t : Nat) :
    canLead t false ∧ canLead t true ↔ 21 ≤ t ∧ t ≤ 24 := by
  rw [priority,priority]
  rfl

theorem released {P A : Type} (c : PerformanceInKind.Case P A) (who against : P) (what : Content A) :
    report .offset 1400 24 = .ok (0,2300,300,2000,600) ∧
    ¬ (Status.released .contractEnded).MayDemand c who against what :=
  ⟨workAt.2.2.1,releaseEndsOriginalClaim .contractEnded c who against what⟩

theorem regress (n : Nat) :
    BookPointLoss.recourse false = .ok ⟨.regress,100,100,30,0,70⟩ ∧
    BookPointLoss.recourse true = .ok ⟨.regress,100,0,0,0,100⟩ ∧
    BookPointLoss.replaceClaim n = .ok ⟨100,min n 100,0,min n 100⟩ :=
  ⟨BookPointLoss.notice.1,BookPointLoss.notice.2,BookPointLoss.independent n⟩

end Obligations.Audit.BookBalanceCuts
