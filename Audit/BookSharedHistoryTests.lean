import Audit.BookSharedHistoryCheck
namespace Obligations.Audit.BookSharedHistory
open BookSemantic BookUnified BookBeneficiary
variable {I : Type}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def review (xs : List (List Point)) : Option Bool :=
  if xs.all (chronological ⟨0,0⟩) then
    some (together (xs.map (sample .author)))
  else none

theorem reviewed (xs : List (List Point)) (b : Bool) :
    review xs = some b ↔
      (∀ h ∈ xs, Trace ⟨0,0⟩ h) ∧
      (b = true ↔ ∃ o, ∀ h ∈ xs, realizes (sample .author h) o) := by
  have v : xs.all (chronological ⟨0,0⟩) = true ↔ ∀ h ∈ xs, Trace ⟨0,0⟩ h := by
    simp [List.all_eq_true,chronology]
  unfold review
  split
  · rename_i h
    have ok : ∀ a ∈ xs.map (sample .author), model.admissible a := by
      intro a ha
      obtain ⟨l,m,rfl⟩ := List.mem_map.mp ha
      exact ⟨rfl,rfl,v.mp h l m⟩
    have e := exact _ ok
    simp only [List.mem_map] at e
    have h' : together (xs.map (sample .author)) = true ↔
        ∃ o, ∀ l ∈ xs, realizes (sample .author l) o := by
      rw [e]
      constructor
      · rintro ⟨o,good⟩
        exact ⟨o,fun l m => good _ ⟨l,m,rfl⟩⟩
      rintro ⟨o,good⟩
      refine ⟨o,?_⟩
      rintro _ ⟨l,m,rfl⟩
      exact good l m
    rw [← h',← v]
    cases b <;> cases together (xs.map (sample .author)) <;> simp [h]
  · rename_i h
    simp [← v,h]

theorem cases3 :
    review [[⟨410,25⟩],[⟨412,28⟩]] = some false ∧
    review [[⟨410,25⟩],[⟨412,27⟩]] = some true ∧
    review [[⟨412,27⟩,⟨410,25⟩]] = none := by exact ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookSharedHistory
