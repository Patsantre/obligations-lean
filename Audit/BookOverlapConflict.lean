import Audit.BookOverlapWorlds
namespace Obligations.Audit.BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (cases : I → Case Id Party r)
local notation "P" => fun i => planOf (cases i)
variable (edge : Portfolio.Links I) (scope : (I → Lawsuits Id Party) → Prop)
local notation "Base" => unified cases edge scope
variable (tie : I → I → Topic → Prop)

local notation "Plans" => fun x => planOf (copies cases scope x)
local notation "History" => localHistory scope

def rejectedList (ids : List I) :=
  ¬ ∃ x : I → Picks, (∀ i ∈ ids, x i ∈ menu (cases i)) ∧
    ∀ i ∈ ids, ∀ j ∈ ids, ∀ k, linkedTopic cases tie i j k → x i k = x j k

def incompatiblePath :=
  ∃ x z, Joined (augmented (copies cases scope) (within edge scope) History) x z ∧
    Portfolio.upper Plans History z < Portfolio.lower Plans History x

theorem obstruction (live : ∃ h, scope h) :
    ¬ JointlyRealizable (simultaneous105 cases edge scope tie) ↔
      (∃ ids, rejectedList cases tie ids) ∨ incompatiblePath cases edge scope := by
  rw [simultaneous_exact _ _ _ _ live]
  constructor
  · intro fail
    by_cases finite : finiteSelections cases tie
    · right
      apply Classical.byContradiction
      intro none
      exact fail ⟨finite,fun x z path => Nat.le_of_not_gt (fun lt => none ⟨x,z,path,lt⟩)⟩
    left
    exact Classical.byContradiction fun none =>
      finite fun ids => Classical.byContradiction (fun bad => none ⟨ids,bad⟩)
  rintro (⟨ids,bad⟩ | ⟨x,z,path,lt⟩) ⟨finite,ranges⟩
  · exact bad (finite ids)
  exact Nat.not_lt_of_ge (ranges x z path) lt

end Obligations.Audit.BookFill.Identity
