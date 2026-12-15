import Audit.BookReplayControl
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology Consistency BookSuretyPayment Portfolio
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
open Composition Identity
variable {I : Type} (kind : I → Bool) (diff : I → Int) (bounded : ∀ i, 0 ≤ diff i ∧ diff i ≤ 30)

noncomputable def instanceAtDate (n : Int) (hn : 0 ≤ n ∧ n ≤ 30) : Bool → Identity.Case String String sarbash
  | false => identityCase true true true true .deathFirst n 100 8 500 300 partialSale accountMinor
    minor resaleMinor registeredMinor (by rfl) hn
  | true => identityCase false false false false .liquidationFirst n 200 9 300 700 majorSale accountMajor
    laterSale resaleMajor registeredMajor (by rfl) hn

theorem instance_control (n : Int) (hn : 0 ≤ n ∧ n ≤ 30) (i : Bool) :
    Controlled (instanceAtDate n hn i) n := by
  cases i
  · exact controlled_case true true true true .deathFirst n 100 8 500 300 partialSale accountMinor
      minor resaleMinor registeredMinor (by rfl) hn
  exact controlled_case false false false false .liquidationFirst n 200 9 300 700 majorSale accountMajor
    laterSale resaleMajor registeredMajor (by rfl) hn

noncomputable def familyAt (i : I) := instanceAtDate (diff i) (bounded i) (kind i)

local notation "DS" => familyAt kind diff bounded

theorem facts_exact (h : I → Lawsuits String String) :
    consistentFacts DS h ↔ ∀ i j, kind i = kind j → h i = h j := by
  have key (i j) : sameSnapshot ((DS) i) ((DS) j) ↔ kind i = kind j := by
    unfold familyAt
    cases kind i <;> cases kind j
    · exact iff_of_true ⟨⟨rfl,rfl⟩,rfl,rfl⟩ rfl
    · exact iff_of_false (fun g => (show (8 : Nat) ≠ 9 by decide) g.2.2) Bool.false_ne_true
    · exact iff_of_false (fun g => (show (9 : Nat) ≠ 8 by decide) g.2.2) (by decide)
    exact iff_of_true ⟨⟨rfl,rfl⟩,rfl,rfl⟩ rfl
  constructor
  · exact fun ready i j eq => (ready.2 i j ((key i j).mpr eq)).2.2.2
  intro same
  constructor
  · intro i j _
    unfold familyAt
    cases kind i <;> cases kind j <;> rfl
  intro i j hit
  have eq := (key i j).mp hit
  refine ⟨?_,?_,?_,same i j eq⟩
  all_goals unfold familyAt; rw [eq]; cases kind j <;> rfl

theorem family_exact (tie : I → I → Topic → Prop) :
    JointlyRealizable (together105 DS tie) ↔ ∀ i j, tie i j .distribution → diff i = diff j :=
  controlled_exact DS diff tie (fun i => instance_control (diff i) (bounded i) (kind i)) ((facts_exact kind diff bounded _).mpr
    (fun _ _ _ => rfl))

theorem all_answers :
    JointlyRealizable (together105 DS (fun _ _ _ => True)) ↔ ∀ i j, diff i = diff j := by
  rw [family_exact]
  exact ⟨fun h i j => h i j trivial,fun h i j _ => h i j⟩

end Obligations.Audit.BookFill.ChargeTests
