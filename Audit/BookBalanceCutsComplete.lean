import Audit.BookBalanceCutsShared
namespace Obligations.Audit.BookBalanceCuts
open Damages BookLossCuts CourtInterestSettlement
open Surety (Moment)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (i n a b left : Nat)

open PerformanceAfterLiability
local notation "At" => BookBalanceCuts.shared part objected intact yes seq

theorem examples105 :
    At 100 100 200 150 200 ∧ At 100 100 200 150 350 ∧
    ¬ At 100 100 200 150 351 ∧ ¬ At 99 100 200 150 200 ∧
    At 100 100 400 300 0 ∧ At 100 100 400 300 150 ∧
    BookSecondary.remainder (rest 100 100).total 400 300 0 = 0 ∧
    BookSecondary.remainder (rest 100 100).total 400 300 150 = 0 := by
  simp only [← BookBalanceCuts.decision105]
  decide

theorem boundary105 {P A : Type} (c : PerformanceInKind.Case P A) (who against : P)
    (what : Content A) (u : Moment) (t : Nat) :
    (BookBalanceCuts.accept i n a b left = true ↔ At i n a b left) ∧
    (At i n a b left → 0 < left →
      ∃ o, o ≤ min a b ∧ BookSecondary.remainder (rest i n).total a b o = left ∧
      ∀ j, j ≤ min a b → BookSecondary.remainder (rest i n).total a b j = left → j = o) ∧
    terms.clauseStatus (day 26) (day 30) = .void400 ∧
    ((termsFor (proved 32)).allowed (termsFor (proved 32)).ref u = .ok true ↔
      u.before (day 32) = false) ∧
    ¬ (Status.released .contractEnded).MayDemand c who against what ∧
    (BookRepair.run 100 80 n a false).toOption =
      (BookRepair.run 100 80 n a true).toOption.map (fun v => v + min n (a-80)) ∧
    (canLead t false ∧ canLead t true ↔ 21 ≤ t ∧ t ≤ 24) ∧
    BookPointLoss.recourse false = .ok ⟨.regress,100,100,30,0,70⟩ ∧
    BookPointLoss.recourse true = .ok ⟨.regress,100,0,0,0,100⟩ ∧
    BookPointLoss.replaceClaim n = .ok ⟨100,min n 100,0,min n 100⟩ := by
  exact ⟨BookBalanceCuts.decision105 ..,BookBalanceCuts.inverse105 part objected intact yes seq i n a b left,
    protection,compounded u,(released c who against what).2,extra n a,overlap t,regress n⟩

end Obligations.Audit.BookBalanceCuts
