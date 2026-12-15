import Audit.BookCoherenceDirected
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

def agrees (o : Assessment H Unit → IdentityCompact.Sheet refs D) :=
  ∀ b, scope b → ∀ c, scope c → ∀ k,
    label refs p tag r b k = label refs p tag r c k → o b k = o c k

theorem join (fallback : Outcome K V)
    (ok : ∀ b, scope b → validAt refs p b r)
    (o : Assessment H Unit → IdentityCompact.Sheet refs D)
    (fit : ∀ b, scope b → ∀ i, IdentityCompact.satisfies refs D (assess b r) i (o b))
    (eq : agrees refs p tag r scope o) : uniform refs p tag r scope := by
  letI := Classical.propDecidable
  let base := IdentityCompact.combine refs D fallback (fun _ => none)
  let w : World refs p T := fun k =>
    if h : ∃ b, scope b ∧ label refs p tag r b k.1 = k.2 then o h.choose k.1 else base k.1
  refine ⟨ok,fill refs p w,?_⟩
  intro b hb i
  apply restore refs p tag r b (ok b hb) i
  have same : atHistory refs p tag r b w = o b := by
    funext k
    have h : ∃ c, scope c ∧ label refs p tag r c k = label refs p tag r b k := ⟨b,hb,rfl⟩
    simp only [atHistory,w,dif_pos h]
    exact eq _ h.choose_spec.1 b hb k h.choose_spec.2
  unfold holds
  rw [same]
  exact fit b hb i

theorem join_iff (fallback : Outcome K V) :
    uniform refs p tag r scope ↔ (∀ b, scope b → validAt refs p b r) ∧
      ∃ o, (∀ b, scope b → ∀ i, IdentityCompact.satisfies refs D (assess b r) i (o b)) ∧
        agrees refs p tag r scope o := by
  constructor
  · rintro ⟨ok,w,h⟩
    refine ⟨ok,fun b => atHistory refs p tag r b w,
      fun b hb i => forget refs p tag r b i w (h b hb i),?_⟩
    intro b _ c _ k e
    exact @congrArg _ ((Val) k) _ _ (fun t : Label refs p T k => w ⟨k,t⟩) e
  rintro ⟨ok,o,fit,eq⟩
  exact join refs p tag r scope fallback ok o fit eq

end Obligations.Audit.BookCoherence
