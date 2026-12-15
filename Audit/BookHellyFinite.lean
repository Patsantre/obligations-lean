import Audit.BookEliminateCriterion
namespace Obligations.Audit.BookHelly
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {Q O : Type} (P : Q → O → Prop) (mix : O → O → O → O)

def stable := ∀ i x y z,
  (P i x ∧ P i y) ∨ (P i y ∧ P i z) ∨ (P i z ∧ P i x) → P i (mix x y z)

def pairs := ∀ i j, ∃ o, P i o ∧ P j o

theorem finite (rule : stable P mix) (inh : Nonempty O) (ok : pairs P) :
    ∀ qs : List Q, ∃ o, ∀ q ∈ qs, P q o := by
  suffices h : ∀ n (qs : List Q), qs.length ≤ n → ∃ o, ∀ q ∈ qs, P q o from
    fun qs => h _ qs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    rintro (_|⟨a,l⟩) h
    · exact ⟨Classical.choice inh,by simp⟩
    simp at h
  | succ n ih =>
    rintro (_|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩) h
    · exact ⟨Classical.choice inh,by simp⟩
    · obtain ⟨x,z,_⟩ := ok a a
      exact ⟨x,by simpa using z⟩
    · obtain ⟨x,u,v⟩ := ok a b
      exact ⟨x,by simpa using And.intro u v⟩
    simp only [List.length_cons] at h
    obtain ⟨x,hx⟩ := ih (b::c::l) (by simp;omega)
    obtain ⟨y,hy⟩ := ih (a::c::l) (by simp;omega)
    obtain ⟨z,hz⟩ := ih (a::b::l) (by simp;omega)
    refine ⟨mix x y z,fun q m => rule q x y z ?_⟩
    simp only [List.mem_cons] at m
    rcases m with rfl|rfl|rfl|m
    · exact .inr (.inl ⟨hy _ (.head _),hz _ (.head _)⟩)
    · exact .inr (.inr ⟨hz _ (.tail _ (.head _)),hx _ (.head _)⟩)
    · exact .inl ⟨hx _ (.tail _ (.head _)),hy _ (.tail _ (.head _))⟩
    exact .inl ⟨hx _ (.tail _ (.tail _ m)),hy _ (.tail _ (.tail _ m))⟩

end Obligations.Audit.BookHelly
