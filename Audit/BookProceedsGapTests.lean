import Audit.BookProceedsGap
namespace Obligations.Audit.BookFill.ChargeTests
open BookSanctionTests BookReadings Events Origin Identity BookChronology Consistency
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

open Sales.Reconstruction
def revisedNotices := [statement 8 lotA,statement 9 {lotB with proceeds := 900}]

theorem amounts_from_notices :
    Sales.calculate limited revisedNotices endDate 9 4 =
      some ⟨cappedOut,lotA,[{lotB with proceeds := 900}],0⟩ ∧
    sameDocument limited (Sales.splitAll both lateCredit) provedIV endDate enteredIV ∧
    ¬ (atMove (document limited (Sales.splitAll both lateCredit) provedIV endDate enteredIV) =
      some (assignedValue (Sales.atDate both lateCredit provedIV.effective) provedIV)) := by
  refine ⟨rfl,matching.2,?_⟩
  rw [Sales.original_document limited both lateCredit provedIV 5 endDate enteredIV proved_ok matching.2]
  exact changed_right.2.2.2.2

theorem reconstruction_range (n : Nat) :
    (∃ retained, allocation both lateCredit provedIV n retained) ↔ 400 ≤ n ∧ n ≤ 600 := by
  rw [interval]
  rfl

theorem separate_outcomes :
    allocation both lateCredit provedIV 400 400 ∧ allocation both lateCredit provedIV 600 200 ∧
    ¬ allocation both lateCredit provedIV 600 400 ∧
    ∀ x y, allocation both lateCredit provedIV x y →
      (600 - x) + (400 - y) = 200 := by
  refine ⟨⟨by decide,by decide,rfl⟩,⟨by decide,by decide,rfl⟩,?_,?_⟩
  · intro h
    exact (show (600 : Nat) + 400 ≠ 800 by decide) h.2.2
  intro x y h
  exact accounted both lateCredit provedIV x y h

end Obligations.Audit.BookFill.ChargeTests
