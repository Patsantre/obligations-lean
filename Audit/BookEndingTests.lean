import Audit.BookEndingJoint
import Audit.BookCashScopeTests

namespace Obligations.Audit.BookEnding
open Consistency
open BookCashExitTests (account)
open BookExit (base t yes)
open ClaimTransfer.Statutory (Evidence)

def sample (ordinary : Evidence) (day : Nat) : Assessment (File String) Unit :=
  ⟨⟨base account,⟨"смерть","К",t account 3,.decided true (t account 3)⟩,
    ⟨account.key,.creditor,yes account,.pending⟩,
    ⟨"Д","ликвидация",t account 4,.liquidation,.decided true (t account 4),.pending⟩,
    ordinary⟩,t account day,t account 6,()⟩

theorem before (order : Bool) : read (sample .pending 2) order 5 := by
  cases order <;> exact ⟨_,_,⟨rfl,rfl⟩,rfl⟩

theorem afterDeath (order : Bool) : read (sample .pending 3) order 0 := by
  cases order <;> exact ⟨_,_,⟨rfl,rfl⟩,rfl⟩

theorem afterBoth (order : Bool) : read (sample (yes account) 4) order 0 := by
  cases order <;> exact ⟨_,_,⟨rfl,rfl⟩,rfl⟩

theorem pending (order : Bool) (n : Nat) : ¬ read (sample .pending 4) order n := by
  rintro ⟨mid,out,steps,_⟩
  have ended : (sample .pending 4).history.registry.ended (t account 4) (t account 6) = .ok true := rfl
  have bad : Evidence.pending.atTime (t account 6) = some true := by
    cases order <;> simp only [if_true,Bool.false_eq_true,if_false] at steps
    · exact noSuccessor _ _ _ _ _ _ _ ended steps.1
    · exact noSuccessor _ _ _ _ _ _ _ ended steps.2
  cases bad

example : (joint String).possible (sample .pending 4) none := by
  rintro ⟨i,n,h⟩
  exact pending i n h

example : (joint String).gap (sample .pending 4) () :=
  ⟨true,fun ⟨n,h⟩ => pending true n h⟩

end Obligations.Audit.BookEnding
