import Audit.BookJointAmountsExample
namespace Obligations.Audit.BookJointAmounts
open BookJointChoice
variable {E J V : Type} [DecidableEq E]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open ParagraphFields
variable {X : Type}
open BookFill.Identity BookReadings BookChronology SuretyConsistency
variable {Id P : Type} [DecidableEq Id] [DecidableEq P] {profile : Profile}
  (d : Case Id P profile)
local notation "History" => Lawsuits Id P
open BookFill.ChargeTests BookSuretyPayment
variable (n : Int) (hn : 0 ≤ n ∧ n ≤ 30)
local notation "Small" => instanceAtDate n hn false

variable (hist : J → Lawsuits Id P) (r : J → Nat → List (Content E))

theorem all105 (js : List J) (all : ∀ j, j ∈ js) :
    search d hist r js = true ↔ joint d hist r := by
  constructor
  · intro pass
    obtain ⟨m,ok,h⟩ := (found ..).mp pass
    obtain ⟨z,g⟩ := (successful _).mp h
    exact ⟨m,ok,z,fun j => g _ (List.mem_map.mpr ⟨j,all j,rfl⟩)⟩
  exact fun h => (decide105 ..).mp h js

def inputs := [Source.first,.second,.third]

def key (j : Source) :=
  (docket (BookFill.receive cappedOut 5 partialSale) endDate 8 500 (history j)).history

def run (floor cap trigger : Nat) :=
  compute (requirements floor cap trigger) key inputs

theorem computed (floor cap trigger : Nat) :
    run floor cap trigger = true ↔ max 400 (max floor trigger) ≤ min 500 cap := by
  have full : ∀ j, j ∈ inputs := by intro j; cases j <;> decide
  have k : key = (fun j => bounds (instanceAtDate 0 (by decide) false) (history j)) := by
    funext j
    rfl
  unfold run
  rw [k]
  exact (all105 (instanceAtDate 0 (by decide) false) history (requirements floor cap trigger)
    inputs full).trans (triple105 0 (by decide) floor cap trigger)

theorem boundaries :
    run 400 450 450 = true ∧ run 400 450 451 ≠ true ∧ run 501 520 400 ≠ true := by
  simp only [Ne,computed]
  decide

end Obligations.Audit.BookJointAmounts
