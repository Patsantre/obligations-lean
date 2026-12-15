import Audit.BookProfileTests

namespace Obligations.Audit.BookProfileTests
open Consistency Composition Paragraphs RegistryIdentity BookReadings LocalVariants
open AccordDischargeConsistency (Stage)
open IdentityCompact

def trial (b : Bool) : Test Bool Bool Unit := ⟨input b,[false,true],[()]⟩

theorem test_iff (b : Bool) (r : Profile) :
    passesTest refs plan r (trial b) ↔ r.deferred = b := by
  rw [← possible_iff]
  unfold possible registry
  rw [finite_window _ _ _ _ (valid b r)]
  constructor
  · intro test ids ks
    exact monotone _ _ _ _ _ _ _ (by intro i _; cases i <;> simp [trial])
      (by intro k _; cases k; simp [trial]) test.2
  · intro h
    exact ⟨fun i _ => valid b r i,h _ _⟩

theorem separately : ∀ b, ∃ r, passesTest refs plan r (trial b) :=
  fun b => ⟨{sarbash with deferred := b},(test_iff ..).mpr rfl⟩

theorem together :
    defeats refs plan scope (fun _ => True) [trial false,trial true] := by
  refine ⟨fun _ _ => trivial,?_⟩
  intro r _
  cases h : r.deferred with
  | false => exact ⟨trial true,.tail _ (.head _),by rw [test_iff,h]; decide⟩
  | true => exact ⟨trial false,.head _,by rw [test_iff,h]; decide⟩

theorem no_shared : ¬∃ r, works refs plan scope r := by
  rintro ⟨r,w⟩
  exact (obstruction refs plan scope (fun _ => True)).mpr
    ⟨_,by decide,together⟩ ⟨r,trivial,w⟩

end Obligations.Audit.BookProfileTests
