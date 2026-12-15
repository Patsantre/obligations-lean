import Audit.BookSiteRegisterCross
namespace Obligations.Audit.BookSiteRegister
open BookChoiceGroups PerformanceTerm
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option quotPrecheck false


open BookSite BankPayment
def sample (v : Version) : Case := (BookEarlyRegister.one,v)
def first : Endpoint := ⟨1,1,120⟩
def second : Endpoint := ⟨1,1,121⟩
def third : Endpoint := ⟨2,2,122⟩
def changeAccount : Move Endpoint := ⟨first,⟨second,by decide,2,.creditor⟩,none,7⟩
def relocate : Move Endpoint := ⟨second,⟨third,by decide,4,.creditor⟩,some 3,11⟩
def route := [changeAccount,relocate]
def bare : Version := ⟨9,8,.wire 1,fun _ => none,offices route⟩
def one := sample bare
def delivery := sample {bare with kind := .withCarriage 7, special := fun
    | .contract | .law => some 1 | _ => none, moves := renotify (fun _ => none) bare.moves}
def clash := sample {bare with special := fun
    | .contract => some 1 | .law => some 2 | _ => none}
def move (day fee : Nat) (who : PerformanceCosts.Role) : Move Nat :=
  ⟨1,⟨2,by decide,day,who⟩,none,fee⟩
def zero (who : PerformanceCosts.Role) := sample {bare with moves := [move 4 0 who]}
def transfer : Wire Nat Nat := ⟨1,1,1,none,some 3⟩
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => fun i j => shared part objected intact yes seq 15 (exampleFile 6)
  none Bill single [] [] i j true (12,15) none




theorem examples105 :
    (Sheet) one [delivery] ∧ ¬ (Sheet) clash [] ∧
    ¬ (Sheet) one [sample {bare with moves := [move 5 11 .creditor]}] ∧
    ¬ (Sheet) (zero .creditor) [zero .debtor] ∧
    ¬ (Sheet) (sample {bare with moves := [move 4 11 .creditor,move 5 7 .debtor]}) [] ∧
    ¬ (Sheet) (sample {bare with moves := [move 6 11 .creditor,back]}) [] ∧
    (Sheet) (sample {bare with moves := [move 4 11 .creditor,back]}) [] ∧
    (record one.2).2 4 = ⟨2,0,11,some .creditor⟩ ∧
    result one 4 .strict true 1 = some (.earlyWithoutRight,none) ∧
    result one 4 .strict true 2 = some (.earlyWithoutRight,some true) ∧
    result one 4 .broad true 2 = some (.withinPeriod,some false) ∧
    routed first route 2 first transfer .sarbash = none ∧
    routed first route 2 second transfer .sarbash = some none ∧
    routed first route 2 second transfer .plenum54 = some (some (some 3)) := by
  simp only [← decision105]
  decide

theorem boundary105 :
    (Sheet) one [delivery] ∧
    (∀ site, (∃ t, result one 4 .strict true site = some (t,some true)) ↔ site = 2) ∧
    (∀ d, ((record one.2).2 d).place = (location first d route).office ∧
      charge .creditor d route = ((record one.2).2 d).creditor + charge .creditor d (retained route)) ∧
    charge .creditor 4 route = 18 ∧ charge .creditor 4 (retained route) = 7 := by
  have ok := (examples105 part objected intact yes seq).1
  refine ⟨ok,?_,?_,rfl,rfl⟩
  · intro site
    refine (refusal105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
      one [delivery] true (12,15) none ok delivery (by simp) 4 site true).trans ?_
    exact and_iff_left ⟨rfl,rfl,rfl,by decide,rfl⟩
  intro d
  have h := wire105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
    one [delivery] true (12,15) none ok one (by simp) first route
    ⟨rfl,by decide,rfl,by decide,trivial⟩ rfl rfl d second transfer .creditor
  exact ⟨h.1,h.2.1⟩

end Obligations.Audit.BookSiteRegister
