import Audit.BookEarlyWindows
namespace Obligations.Audit.BookEarly
open Consistency Composition

open PaymentAllocation RecipientPayment SplitTransferAccrual InstallmentTender TimingOfSale
variable {K P I : Type} {s : Sales K P I}

open PerformanceTerm
variable (w : Starts) (i : Side) (day : Nat)

def period (last : Nat) : Window := ⟨w.first i last,last,w.ordered i last⟩

theorem ordered_parts (x y : Nat) (le : x ≤ y) (openY : w.first i y ≤ day) :
    w.first i x ≤ day := Nat.le_trans (w.monotone i x y le) openY

theorem premature (p : EarlyPolicy) (last : Nat) :
    classify (period w i last) p day = .earlyWithoutRight ↔
      day < w.first i last ∧ p.permits = false := by
  cases h : p.permits <;> simp [classify,period,h] <;> repeat' split <;> simp_all

variable (st next : State s) (terms : Terms K) (e : Evidence)
theorem tranche (last : Nat)
    (one : (schedule st terms i).schedule = [⟨last,(schedule st terms i).principal⟩])
    (within : applied st next i ≤ ((schedule st terms i).position day).balance) :
    required w i day st next terms e =
      if classify (period w i last) (e.policy i) day = .earlyWithoutRight
      then applied st next i else 0 := by
  unfold required available
  simp only [one,opened,List.map]
  by_cases early : day < w.first i last
  · have eq : Security.totalBy [⟨w.first i last,(schedule st terms i).principal⟩] day = 0 := by
      simp [Security.totalBy,Nat.not_le_of_lt early]
    rw [eq]
    cases h : (e.policy i).permits <;> simp [classify,period,h,early]
  have zero : classify (period w i last) (e.policy i) day ≠ .earlyWithoutRight :=
    fun h => early ((premature ..).mp h).1
  have eq : Security.totalBy [⟨w.first i last,(schedule st terms i).principal⟩] day =
      (schedule st terms i).principal := by simp [Security.totalBy,Nat.le_of_not_gt early]
  rw [eq,if_neg zero]
  simp only [Security.Installments.position,Security.Installments.positionAfterReturns,Nat.sub_zero] at *
  by_cases opened : day < (schedule st terms i).openedOn <;> simp [opened] at within ⊢ <;>
    intro _ <;> omega

end Obligations.Audit.BookEarly
