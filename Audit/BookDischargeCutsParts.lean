import Audit.BookWarningCutsComplete
import Audit.BookDischargeTests
namespace Obligations.Audit.BookDischargeCuts
open Surety Surety.Change Surety.Lifecycle Surety.Deadline
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable {K P : Type} [DecidableEq K] [DecidableEq P]

variable (cash withoutFirst afterFirst : Nat) (split : PaymentSplit)

def matchesSplit :=
  split.creditedFromSurety + split.excess = cash ∧
  split.creditedFromSurety = afterFirst ∧
  split.creditedFromSurety + split.repeated ≤ cash ∧
  (if split.creditedFromSurety + split.repeated = cash then cash ≤ withoutFirst
   else withoutFirst = split.creditedFromSurety + split.repeated)

instance : Decidable (matchesSplit cash withoutFirst afterFirst split) := by
  unfold matchesSplit
  infer_instance

theorem identify (positive : 0 < split.repeated) :
    splitPayment cash withoutFirst afterFirst = split ↔
      matchesSplit cash withoutFirst afterFirst split := by
  rcases split with ⟨a,b,c⟩
  simp only [matchesSplit,splitPayment,PaymentSplit.mk.injEq] at *
  split <;> omega

theorem uniqueAfter (positive : 0 < split.repeated)
    (same : splitPayment cash withoutFirst afterFirst = split)
    (a b : Nat) :
    splitPayment cash a b = split ↔ b = afterFirst ∧ min cash a = min cash withoutFirst := by
  rw [identify _ _ _ _ positive] at same ⊢
  unfold matchesSplit at *
  split at same <;> split <;> omega

open BookDischarge
variable (t : Tranche) (day : Nat)

def parts :=
  let r := reading t.initial t.change day day
  let cap := min r.debtor.principal r.surety.principal
  PrincipalParts.mk cap (r.debtor.principal-cap)

theorem coveredAmount (paid : List Nat) (filed : Nat) :
    min (reduce (parts t day) .unsecuredFirst paid).secured filed =
      min filed (min (reading t.initial t.change day day).surety.principal
        ((reading t.initial t.change day day).debtor.principal-total paid)) := by
  rw [liquidation]
  simp only [parts]
  omega

theorem unchanged (a : Amendment) (atDate : a.effectiveOn ≤ day)
    (no : approved t.initial a day day = false) (full : a.cappedIncreases = none)
    (paid : List Nat) (filed : Nat) :
    min (reduce (parts {t with change := some a} day) .unsecuredFirst paid).secured filed =
      min filed (min t.initial.principal (a.revised.principal-total paid)) := by
  rw [coveredAmount]
  simp only [fallback t.initial a day day atDate no full]

theorem liquidatedSplit (paid : List Nat) (filed : Nat) :
    let r := reading t.initial t.change day day
    let x := (reduce (parts t day) .unsecuredFirst paid).secured
    splitPayment cash (min filed (min r.surety.principal (r.debtor.principal-total paid))) afterFirst =
      splitPayment cash (min x filed) afterFirst := by
  simp only [coveredAmount]

end Obligations.Audit.BookDischargeCuts
