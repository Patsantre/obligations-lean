import Audit.BookYieldRegisterInterval
namespace Obligations.Audit.BookYieldRegister
open BookChoiceGroups InterestForUse
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option quotPrecheck false




def calendar (absent : Bool) (i : Nat) : Day :=
  ⟨.common,if i = 1 then some 35000 else if absent && i == 2 then none else some 365000,
    some 730000,none⟩
def sample (v : Version) : Case := (BookFXRegister.changing,v)
def base : Version := ⟨true,false,some .agreement,1,calendar false,
  .stipulated .businessOfBoth 9,.agreedHalfUp,10,2,3,20⟩
def one := sample base
def absent := sample {base with calendar := calendar true}
def deposit := sample {base with cap := .stipulated .bankDeposit 9}
def plain := sample {base with cap := .noClause}
def excessive := sample {base with cap := .stipulated .businessOfBoth 11}
def oldOnly := sample {base with revised := none}
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => fun i j => shared part objected intact yes seq 15 (exampleFile 6)
  none Bill single [] [] i j true (12,15) none






theorem examples105 :
    (Sheet) one [deposit] ∧ (Sheet) absent [] ∧
    ¬ (Sheet) one [absent] ∧ ¬ (Sheet) one [plain] ∧ ¬ (Sheet) one [oldOnly] ∧
    (Sheet) plain [sample {base with cap := .stipulated .ordinary 9}] ∧
    result one false false 2 = some (.rubles,true,.booked 3 ⟨0,0,16,3⟩ 0) ∧
    result one false false 3 = some (.rubles,true,.booked 10 ⟨0,2,42,3⟩ 0) ∧
    result one true false 2 = none ∧
    result one true true 3 = some (.rubles,true,.booked 20 ⟨0,12,42,3⟩ 0) ∧
    result oldOnly true true 3 = some (.rubles,false,.booked 0 ⟨0,0,34,3⟩ 0) ∧
    result excessive false false 2 = some (.rubles,false,.failed .insufficientAccruedInterest) ∧
    result absent false false 2 = some (.rubles,true,.failed .rateMissing) := by
  simp only [← decision105]
  decide

def level : Case := (BookFXRegister.one,oldOnly.2)

theorem interval105 :
    (Sheet) level [] ∧
    BookFXRegister.conditional (BookFXRegister.result level.1.2) (some BookFXRegister.low) ∧
    result level false false 2 ≠ result level false false 3 ∧
    (∀ d, BookFXRegister.inside level.1.2.window d →
      result level false true d = some (.rubles,false,noneDue level.2 21)) := by
  have ok : (Sheet) level [] := by simp only [← decision105];decide
  have fixed : BookFXRegister.conditional (BookFXRegister.result level.1.2) (some BookFXRegister.low) :=
    ⟨_,rfl,rfl⟩
  refine ⟨ok,fixed,by decide,?_⟩
  exact stable105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
    level [] true (12,15) none ok level (by simp) true .rubles 21 (by decide) fixed (by decide) rfl

theorem boundary105 :
    (Sheet) one [deposit] ∧ matchesExample one.2 ∧
    rateGap (result absent true false 3) ∧
    (let left : PaymentComponents.Debt := ⟨0,2,42,3⟩
     left.total + deposit.2.paid = (debt deposit.2 42).total + 10 + 0 ∧
     (true = true ↔ active deposit.2 false 3 ∧
       ∃ z, deposit.2.cap.base (debt deposit.2 42) = .ok z ∧ 42 < z)) := by
  obtain ⟨ok,gap,_⟩ := examples105 part objected intact yes seq
  refine ⟨ok,(referenceExact _).mp (by decide),?_,?_⟩
  · apply persists105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
      absent [] true (12,15) none gap absent (by simp) false true false 2 3 (by decide) .rubles
      21 42 (by decide) (by decide) rfl rfl
    exact ⟨.rubles,true,rfl⟩
  exact payment105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
    one [deposit] true (12,15) none ok deposit (by simp) false false 3 .rubles 42 (by decide) rfl
    10 0 ⟨0,2,42,3⟩ true rfl

end Obligations.Audit.BookYieldRegister
