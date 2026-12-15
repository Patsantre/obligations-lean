import Audit.IdentityCompactJoint

namespace Obligations.Audit.IdentityCompact
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants
variable {I C E H R K : Type} {V : K → Type}
variable (refs : I → Reference C E) (d : Data refs H R K V)
  (a : Assessment H R)
variable (ok : ∀ i, validUse (row refs d i) a)

noncomputable def thin (keys : List K) (r : Report (Column (K := K) refs) (Cell refs d)) :
    Report (Column (K := K) refs) (Cell refs d) := by
  letI := Classical.propDecidable
  exact fun
    | .inl k => if k ∈ keys then r (.inl k) else none
    | .inr s => r (.inr s)

def matchFields (keys : List K) (i : I) (o : Sheet refs d) :=
  d.active i a = true → ∃ x,
    Witness (localAt refs d (index refs i)).model (inputs refs d a (index refs i)) x ∧
    extendsReport o (thin refs d keys (recordAt refs d i x))

theorem smaller (ks ls : List K) (le : ∀ k ∈ ks, k ∈ ls) (i : I) (o : Sheet refs d)
    (h : matchFields refs d a ls i o) : matchFields refs d a ks i o := by
  intro on
  obtain ⟨x,w,e⟩ := h on
  refine ⟨x,w,?_⟩
  rintro (k|s) v eq
  · by_cases m : k ∈ ks
    · exact e (.inl k) v (by simpa [thin,m,le k m] using eq)
    · simp [thin,m] at eq
  · exact e (.inr s) v eq

noncomputable def fieldTests (p : I × List K) :
    FiniteCharacter.Tests (matchFields refs d a p.2 p.1) := by
  obtain ⟨i,ks⟩ := p
  by_cases on : d.active i a = true
  · have cs := finite_witnesses (number refs (index refs i)) (d.args (index refs i))
      (inputs refs d a (index refs i)) ((ok i on).1)
    refine FiniteCharacter.single _ (cs.choose.map fun x => thin refs d ks (recordAt refs d i x)) ?_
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

theorem full (i : I) (o : Sheet refs d) :
    satisfies refs d a i o ↔ ∀ ks, matchFields refs d a ks i o := by
  constructor
  · intro h ks on
    obtain ⟨x,w,e⟩ := h on
    refine ⟨x,w,?_⟩
    rintro (k|s) v eq
    · by_cases m : k ∈ ks
      · exact e (.inl k) v (by simpa [thin,m] using eq)
      · simp [thin,m] at eq
    · exact e (.inr s) v eq
  · intro all on
    obtain ⟨x,w,e⟩ := all [] on
    have stamp (ks : List K) (y : Answer refs d (index refs i))
        (e : extendsReport o (thin refs d ks (recordAt refs d i y)))
        (f : fixed (number refs (index refs i)) = false) :
        o (.inr (index refs i)) = some y :=
      e (.inr (index refs i)) _ (by simp [thin,recordAt,f])
    refine ⟨x,w,(split ..).mpr ⟨?_,stamp [] x e⟩⟩
    intro k v h
    obtain ⟨y,z,g⟩ := all [k] on
    have eq : d.write i x = d.write i y := by
      cases f : fixed (number refs (index refs i)) with
      | true => exact (ok i on).2 x y w z (fixed_same _ f _ _ _ _ (ok i on).1 w z)
      | false => rw [Option.some.inj ((stamp [] x e f).symm.trans (stamp [k] y g f))]
    rw [eq] at h
    exact g (.inl k) v (by simpa [thin,recordAt] using h)

end Obligations.Audit.IdentityCompact
