import Audit.BookHellyConflict
namespace Obligations.Audit.BookLocalGlobal
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open BookHelly
variable {Q O : Type} (P : Q → O → Prop)

def twoSuffice := ∀ keep : Q → Prop,
  (∀ i, keep i → ∀ j, keep j → ∃ o, P i o ∧ P j o) →
    ∃ o, ∀ i, keep i → P i o

def majority (x y z : O) (i : Q) :=
  (P i x ∧ P i y) ∨ (P i y ∧ P i z) ∨ (P i z ∧ P i x)

theorem agree (x y z : O) (i j : Q)
    (u : majority P x y z i) (v : majority P x y z j) : ∃ o, P i o ∧ P j o := by
  rcases u with ⟨a,b⟩|⟨b,c⟩|⟨c,a⟩ <;> rcases v with ⟨d,e⟩|⟨e,f⟩|⟨f,d⟩ <;>
    first | exact ⟨x,a,d⟩ | exact ⟨y,b,e⟩ | exact ⟨z,c,f⟩

theorem characterization (qs : List Q) (all : ∀ i, i ∈ qs) :
    twoSuffice P ↔ Nonempty O ∧ ∃ op, stable P op := by
  constructor
  · intro h
    have merged (x y z : O) := h (majority P x y z) (fun i u j v => agree P x y z i j u v)
    obtain ⟨o,_⟩ := h (fun _ => False) (by simp)
    exact ⟨⟨o⟩,fun x y z => (merged x y z).choose,
      fun i x y z => (merged x y z).choose_spec i⟩
  rintro ⟨inh,op,rule⟩ keep pair
  let R := fun i o => keep i → P i o
  have good : stable R op := by
    intro i x y z h k
    apply rule
    rcases h with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
    · exact .inl ⟨u k,v k⟩
    · exact .inr (.inl ⟨u k,v k⟩)
    exact .inr (.inr ⟨u k,v k⟩)
  have ps : pairs R := by
    intro i j
    by_cases u : keep i
    · by_cases v : keep j
      · obtain ⟨o,l,r⟩ := pair i u j v
        exact ⟨o,fun _ => l,fun _ => r⟩
      obtain ⟨o,l,_⟩ := pair i u i u
      exact ⟨o,fun _ => l,fun k => False.elim (v k)⟩
    by_cases v : keep j
    · obtain ⟨o,_,r⟩ := pair j v j v
      exact ⟨o,fun k => False.elim (u k),fun _ => r⟩
    exact ⟨Classical.choice inh,fun k => False.elim (u k),fun k => False.elim (v k)⟩
  obtain ⟨o,g⟩ := finite R op good inh ps qs
  exact ⟨o,fun i => g i (all i)⟩

end Obligations.Audit.BookLocalGlobal
