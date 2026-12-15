import Audit.BookProceedsOutcomes
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

open PersonalLiquidationConsistency (Sequence)
open Damages DefaultInterest

def agrees {I V : Type} [DecidableEq V] (x : Except I V) (v : V) :=
  decide (x.toOption = some v)

theorem agrees_iff {I V : Type} [DecidableEq V] (x : Except I V) (v : V) :
    agrees x v = true ↔ x = .ok v := by
  cases x <;> simp [agrees,Except.toOption]

def checkBill (e : Edit) (a : Accrued) :=
  let q := bill e a
  agrees ((BookSanctions.hearing q).checkTariff (BookSanctions.tariff q)
    (BookSanctions.file q)) () &&
  agrees ((account e).price (BookSanctions.file q) {} cutDay cutDay) (BookSanctions.price q)

def checkPrice (e : Edit) := (assess e).toOption.any (checkBill e)

theorem any_iff {I V : Type} (x : Except I V) (test : V → Bool) :
    x.toOption.any test = true ↔ ∃ v, x = .ok v ∧ test v = true := by
  cases x <;> simp [Except.toOption,Option.any]

theorem check_iff (e : Edit) : checkPrice e = true ↔ priced e := by
  have simple (a : Accrued) : verified e a ↔ assess e = .ok a ∧ checkBill e a = true := by
    simp only [verified,checkBill,Bool.and_eq_true,agrees_iff]
  unfold priced checkPrice
  rw [any_iff]
  exact exists_congr (fun a => (simple a).symm)

inductive Stage where
  | unchanged
  | revise
  | paid
  | absent
  deriving DecidableEq, Repr

def stage (e : Edit) (cash : Nat) :=
  let j := junior e cash
  if j ≤ 400 then Stage.unchanged
  else if j < 750 then Stage.revise
  else if j < 1000 then Stage.paid
  else Stage.absent

def run105 (e : Edit) (cash : Nat) :=
  let checked := checkPrice e
  let s := stage e cash
  (checked && decide (s = .unchanged),
    checked && decide (s = .unchanged ∨ s = .revise))

variable (part objected intact yes : Bool) (seq : Sequence)
variable (e : Edit) (cash : Nat)

theorem decision105 :
    ((run105 e cash).1 = true ↔ realized part objected intact yes seq e cash) ∧
    ((run105 e cash).2 = true ↔ rerouted part objected intact yes seq e cash) := by
  rw [fixed105,rerouted105]
  simp only [run105,Bool.and_eq_true,check_iff,decide_eq_true_eq]
  have a : stage e cash = .unchanged ↔ junior e cash ≤ 400 := by
    simp [stage]
    split <;> simp_all <;> split <;> simp_all
  have b : (stage e cash = .unchanged ∨ stage e cash = .revise) ↔ junior e cash < 750 := by
    dsimp only [stage]
    split <;> first | (simp; omega) | (split <;> first | (simp; omega) | (split <;> simp <;> omega))
  rw [b,a]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem classification :
    (stage e cash = .unchanged ↔ junior e cash ≤ 400) ∧
    (stage e cash = .revise ↔ 400 < junior e cash ∧ junior e cash < 750) ∧
    (stage e cash = .paid ↔ 750 ≤ junior e cash ∧ junior e cash < 1000) ∧
    (stage e cash = .absent ↔ junior e cash = 1000) := by
  have := (amounts e cash).1
  dsimp only [stage]
  split <;> first | (simp; omega) | (split <;> first | (simp; omega) | (split <;> simp <;> omega))

end Obligations.Audit.BookEarlySale
