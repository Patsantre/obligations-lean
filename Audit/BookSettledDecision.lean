import Audit.BookSettledCases
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable (part objected intact yes : Bool) (seq : Sequence)
variable (e : Edit) (cash : Nat)

def verdict105 := if checkPrice e then some (stage e cash) else none

def caseFor : Stage → Prop
  | .unchanged => realized part objected intact yes seq e cash
  | .revise => ¬ realized part objected intact yes seq e cash ∧ rerouted part objected intact yes seq e cash
  | .paid => paidCase part objected intact yes seq e cash
  | .absent => emptyCase part objected intact yes seq e cash

theorem decisionFor (s : Stage) :
    verdict105 e cash = some s ↔ caseFor part objected intact yes seq e cash s := by
  have eq : verdict105 e cash = some s ↔ priced e ∧ stage e cash = s := by
    unfold verdict105
    rw [← check_iff]
    cases checkPrice e <;> simp
  rw [eq]
  obtain ⟨h,i,j,k⟩ := classification e cash
  cases s <;> simp only [caseFor,h,i,j,k,fixed105,rerouted105,paid101,absent91]
  constructor
  · rintro ⟨ok,lo,hi⟩
    exact ⟨fun old => Nat.not_le_of_gt lo old.2,ok,hi⟩
  rintro ⟨no,ok,hi⟩
  exact ⟨ok,Nat.lt_of_not_ge (fun le => no ⟨ok,le⟩),hi⟩

theorem uniqueCase :
    (∃ s, caseFor part objected intact yes seq e cash s ∧
      ∀ t, caseFor part objected intact yes seq e cash t → t = s) ↔ priced e := by
  simp only [← decisionFor,← check_iff,verdict105]
  cases checkPrice e <;> simp

theorem noCase :
    (¬ ∃ s, caseFor part objected intact yes seq e cash s) ↔ ¬ priced e := by
  simp only [← decisionFor,← check_iff,verdict105]
  cases checkPrice e <;> simp

theorem populated :
    PathOK continued ∧ ResaleOK limited partialSale provedIV 5 endDate ∧
    TitleOK limited partialSale provedIV endDate enteredIV accountMinor ∧
    sameDocument limited partialSale provedIV endDate enteredIV :=
  ⟨path_ok,resaleMinor,registeredMinor,rfl⟩

theorem settledExamples :
    verdict105 decrease 400 = some .unchanged ∧ verdict105 decrease 401 = some .revise ∧
    verdict105 decrease 749 = some .revise ∧ verdict105 decrease 750 = some .paid ∧
    verdict105 decrease 999 = some .paid ∧ verdict105 decrease 1000 = some .absent ∧
    verdict105 fractional 1000 = none := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookEarlySale
