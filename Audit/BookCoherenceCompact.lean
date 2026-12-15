import Audit.BookCoherenceRule
namespace Obligations.Audit.BookCoherence
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H K T : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V)
  (tag : Assessment H Unit → K → T) (r : Profile)
local notation "D" => data refs p
local notation "Col" => IdentityCompact.Column (K := K) refs
local notation "Val" => IdentityCompact.Cell refs (data refs p)

variable (scope : Assessment H Unit → Prop)
local notation "Req" => Subtype scope × I


def uniform := (∀ b, scope b → validAt refs p b r) ∧ ∃ w, ∀ b, scope b → ∀ i, answers refs p tag r b i w

def batch (xs : List (Req)) :=
  ∃ w, ∀ q ∈ xs, answers refs p tag r q.1.val q.2 w

theorem compact : uniform refs p tag r scope ↔ (∀ b, scope b → validAt refs p b r) ∧ ∀ xs, batch refs p tag r scope xs := by
  constructor
  · rintro ⟨ok,w,h⟩
    exact ⟨ok,fun _ => ⟨w,fun q _ => h _ q.1.property q.2⟩⟩
  rintro ⟨ok,pass⟩
  let pred := fun q : (Req) => holds refs p tag r q.1.val q.2
  have finite : FiniteCharacter.finiteCases pred := by
    intro xs
    obtain ⟨w,h⟩ := pass xs
    exact ⟨w,fun q m => forget refs p tag r _ _ w (h q m)⟩
  obtain ⟨w,h⟩ := (FiniteCharacter.compact pred
    (fun q => tests refs p tag r _ (ok _ q.1.property) q.2)).mpr finite
  exact ⟨ok,fill refs p w,fun b hb i => restore refs p tag r b (ok b hb) i w (h (⟨b,hb⟩,i))⟩

theorem pointwise (h : uniform refs p tag r scope) : works refs p scope r := by
  obtain ⟨ok,w,h⟩ := h
  refine ⟨ok,?_⟩
  rintro ⟨u,c,k,v⟩ ⟨hb,e⟩
  change v = r at e
  subst v
  let b : Assessment H Unit := ⟨u,c,k,()⟩
  apply (IdentityCompact.whole refs D (assess b r) (domain scope r)).mpr
  let o := atHistory refs p tag r b w
  exact ⟨IdentityCompact.global refs D o,fun s => o (.inr s),fun i _ => h b hb i⟩

end Obligations.Audit.BookCoherence
