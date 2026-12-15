import Audit.BookJointAmountsPrint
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

variable (hist : J → Lawsuits Id P) (r : J → Nat → List (Content E))

def joint :=
  ∃ m, BookGround.printed d (byDocket d) m ∧
    ∃ z, ∀ j, covers z (r j (m (hist j)))

theorem field_exact :
    joint d hist r ↔
      ∃ n : FilingBounds → Nat, ∃ z : E → Prop, ∀ j,
        n (bounds d (hist j)) ∈ values (bounds d (hist j)) ∧
          covers z (r j (n (bounds d (hist j)))) := by
  constructor
  · rintro ⟨m,ok,z,h⟩
    refine ⟨factor d m,z,fun j => ?_⟩
    rw [recover d m ok]
    exact ⟨((printed d m).mp ok).1 _,h j⟩
  rintro ⟨n,z,h⟩
  refine ⟨_,complete d n,z,fun j => ?_⟩
  simpa only [fill,if_pos (h j).1] using (h j).2

theorem finite105 :
    joint d hist r ↔
      ∀ js : List J, ∃ m, BookGround.printed d (byDocket d) m ∧
        solve (js.map (fun j => r j (m (hist j)))) ≠ [] := by
  constructor
  · rintro ⟨m,ok,z,h⟩ js
    refine ⟨m,ok,(successful _).mpr ⟨z,?_⟩⟩
    intro row mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact h j
  intro all
  apply (field_exact d hist r).mpr
  apply (many (fun j => bounds d (hist j)) values r).mpr
  intro js
  obtain ⟨m,ok,yes⟩ := all js
  obtain ⟨z,h⟩ := (successful _).mp yes
  refine ⟨factor d m,z,fun j mem => ?_⟩
  rw [recover d m ok]
  exact ⟨((printed d m).mp ok).1 _,h _ (List.mem_map.mpr ⟨j,mem,rfl⟩)⟩

theorem failure105 :
    ¬ joint d hist r ↔
      ∃ js : List J, ∀ m, BookGround.printed d (byDocket d) m →
        solve (js.map (fun j => r j (m (hist j)))) = [] := by
  rw [finite105]
  constructor
  · intro no
    apply Classical.byContradiction
    intro deny
    apply no
    intro js
    apply Classical.byContradiction
    intro bad
    refine deny ⟨js,fun m ok => ?_⟩
    exact Classical.byContradiction fun neq => bad ⟨m,ok,neq⟩
  rintro ⟨js,no⟩ all
  obtain ⟨m,ok,h⟩ := all js
  exact h (no m ok)

end Obligations.Audit.BookJointAmounts
