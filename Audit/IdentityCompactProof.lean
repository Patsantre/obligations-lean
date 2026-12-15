import Audit.IdentityCompact

namespace Obligations.Audit.IdentityCompact
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants
variable {I C E H R K : Type} {V : K → Type}
variable (refs : I → Reference C E) (d : Data refs H R K V)
  (a : Assessment H R)

variable (ok : ∀ i, validUse (row refs d i) a)

noncomputable def tests (i : I) : FiniteCharacter.Tests (satisfies refs d a i) := by
  by_cases on : d.active i a = true
  · have cs := finite_witnesses (number refs (index refs i)) (d.args (index refs i))
      (inputs refs d a (index refs i)) ((ok i on).1)
    refine FiniteCharacter.single _ (cs.choose.map (recordAt refs d i)) ?_
    intro o
    obtain ⟨sound,cover⟩ := cs.choose_spec
    constructor
    · intro w
      obtain ⟨x,h,e⟩ := w on
      obtain ⟨y,m,s⟩ := cover x h
      rw [invariant refs d a i on (ok i) x y h (sound y m) s] at e
      exact ⟨_,List.mem_map.mpr ⟨y,m,rfl⟩,e⟩
    · rintro ⟨r,m,e⟩ _
      obtain ⟨y,h,rfl⟩ := List.mem_map.mp m
      exact ⟨y,sound y h,e⟩
  · exact ⟨Empty,fun _ => [],fun _ => ⟨fun _ j => Empty.elim j,fun _ h => False.elim (on h)⟩⟩

def combine (o : Outcome K V) (x : ∀ s, Option (Answer refs d s)) : Sheet refs d
  | .inl k => o k
  | .inr s => x s

def realizes (enabled : I → Prop) :=
  ∃ (o : Outcome K V) (x : ∀ s, Option (Answer refs d s)),
    ∀ i, enabled i → d.active i a = true → ∃ y,
      x (index refs i) = some y ∧
      Witness (localAt refs d (index refs i)).model (inputs refs d a (index refs i)) y ∧
      extendsReport o (d.write i y)

theorem realizes_iff (enabled : I → Prop) :
    realizes refs d a enabled ↔ ∃ o, ∀ i, enabled i → satisfies refs d a i o := by
  constructor
  · rintro ⟨o,x,h⟩
    refine ⟨combine refs d o x,?_⟩
    intro i m on
    obtain ⟨y,e,w,p⟩ := h i m on
    exact ⟨y,w,(split ..).mpr ⟨p,fun _ => e⟩⟩
  · rintro ⟨o,h⟩
    letI := Classical.propDecidable
    let modelAt := fun s => (localAt refs d s).model
    let good := fun s => (modelAt s).admissible (inputs refs d a s)
    have one (s) (valid : good s) := (localAt refs d s).registered.realizable
      (entry (number refs s)).proved (inputs refs d a s) valid
    let choice : ∀ s, Option (Answer refs d s) := fun s =>
      if fixed (number refs s) then
        if g : good s then some (one s g).choose else none
      else o (.inr s)
    refine ⟨global refs d o,choice,?_⟩
    intro i m on
    obtain ⟨x,w,e⟩ := h i m on
    obtain ⟨p,q⟩ := (split ..).mp e
    let s := index refs i
    have g : good s := (ok i on).1
    cases f : fixed (number refs (index refs i)) with
    | false => exact ⟨x,by simp [choice,f,q f],w,p⟩
    | true =>
      have y := one s g
      have eq := fixed_same _ f _ _ x y.choose g w y.choose_spec
      refine ⟨y.choose,?_,y.choose_spec,?_⟩
      · simp only [choice,f,if_true,dif_pos g]
      · have ew : d.write i x = d.write i y.choose := (ok i on).2 _ _ w y.choose_spec eq
        rwa [← ew]

end Obligations.Audit.IdentityCompact
