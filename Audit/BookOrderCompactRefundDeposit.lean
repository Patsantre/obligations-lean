import Audit.BookOrderCompactRefundNetwork
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Refunds
open SubstitutePerformance
variable {v : Deposit.Venue} {day : Nat} (cash : BookLodging.Cash v day)
  (d : DebtId) (lo : Nat)


def partOf := Portion.mk lo (lo + cash.principal)
def refundAt (r : Nat) : Refund := ⟨d,partOf cash lo,⟨day,0⟩,⟨r,1⟩⟩

def fromCash := match cash.outcome with
  | .lawfullyReturned r _ => if cash.principal = 0 then [] else [refundAt cash d lo r]
  | _ => []

def activeAt (t : Moment) := t.before ⟨day,0⟩ = false ∧
  match cash.outcome with
  | .lawfullyReturned r _ => t.before ⟨r,1⟩ = true
  | _ => True

def depositState : State := fun k t i =>
  k = d ∧ lo ≤ i ∧ i < lo + cash.principal ∧ activeAt cash t

theorem creditDay (n : Nat) :
    activeAt cash ⟨n,1⟩ ↔ cash.outcome.creditVisible n = true := by
  unfold activeAt
  cases cash.outcome <;> simp [Moment.before,DepositOutcome.creditVisible] <;> omega

theorem cashSound : sound (fromCash cash d lo) := by
  unfold fromCash
  cases cash.outcome with
  | held | collected => simp [sound]
  | lawfullyReturned r h =>
    by_cases z : cash.principal = 0
    · simp [sound,z]
    simp [sound,z,validPair,refundAt,partOf,Moment.before]
    omega

theorem cashApplies : applies (fromCash cash d lo) (depositState cash d lo) := by
  intro x m i hit
  unfold fromCash at m
  cases e : cash.outcome with
  | held | collected => simp [e] at m
  | lawfullyReturned r h =>
    by_cases z : cash.principal = 0
    · simp [e,z] at m
    simp [e,z] at m
    subst x
    simp [hits,refundAt,partOf] at hit
    simp [depositState,activeAt,e,refundAt,partOf,hit,Moment.before]
    omega

theorem cashFlow : continues (fromCash cash d lo) (depositState cash d lo) := by
  rintro _ i s t k ⟨rfl,a,b,h,g⟩
  refine ⟨rfl,a,b,transTime h k.1,?_⟩
  cases e : cash.outcome with
  | held | collected => trivial
  | lawfullyReturned r m =>
    have z : cash.principal ≠ 0 := by omega
    rw [e] at g
    exact k.2 (refundAt cash _ lo r) (by simp [fromCash,e,z]) ⟨rfl,a,b⟩ g

end Refunds
end History
end Obligations.Audit.FiniteConsistency
