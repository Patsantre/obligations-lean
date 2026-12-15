import Audit.IdentityCompactFields

namespace Obligations.Audit.IdentityCompact
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants
variable {I C E H R K : Type} {V : K → Type}
variable (refs : I → Reference C E) (d : Data refs H R K V)
  (a : Assessment H R)
variable (domain : Assessment H R → Prop) (ok : ∀ i, validUse (row refs d i) a)

def window (ids : List I) (keys : List K) :=
  ∃ o, ∀ i ∈ ids, matchFields refs d a keys i o

theorem finite_window :
    (∃ out, Witness (model refs d domain) a out) ↔ ∀ ids keys, window refs d a ids keys := by
  rw [whole,realizes_iff refs d a ok]
  simp only [true_implies]
  constructor
  · rintro ⟨o,h⟩ ids keys
    exact ⟨o,fun i _ => (full refs d a ok i o).mp (h i) keys⟩
  · intro win
    let P := fun p : I × List K => matchFields refs d a p.2 p.1
    have finite : FiniteCharacter.finiteCases P := by
      intro xs
      obtain ⟨o,h⟩ := win (xs.map Prod.fst) (xs.bind Prod.snd)
      refine ⟨o,?_⟩
      intro p m
      have sub (k : K) (e : k ∈ p.2) : k ∈ xs.bind Prod.snd :=
        (Composition.member_bind ..).mpr ⟨p,m,e⟩
      exact smaller _ _ _ _ _ sub _ _ (h p.1 (List.mem_map.mpr ⟨p,m,rfl⟩))
    obtain ⟨o,h⟩ := (FiniteCharacter.compact P (fieldTests refs d a ok)).mpr finite
    exact ⟨o,fun i => (full refs d a ok i o).mpr (fun ks => h (i,ks))⟩

theorem failure :
    (¬ ∃ out, Witness (model refs d domain) a out) ↔
      ∃ ids keys, ¬window refs d a ids keys := by
  rw [finite_window refs d a domain ok]
  simp only [Classical.not_forall]

theorem monotone (xs ys : List I) (ks ls : List K)
    (sub : ∀ i ∈ xs, i ∈ ys) (le : ∀ k ∈ ks, k ∈ ls)
    (w : window refs d a ys ls) : window refs d a xs ks := by
  obtain ⟨o,h⟩ := w
  exact ⟨o,fun i m => smaller _ _ _ _ _ le i o (h i (sub i m))⟩

end Obligations.Audit.IdentityCompact
