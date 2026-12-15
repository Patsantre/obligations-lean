import Audit.BookGroundCore
namespace Obligations.Audit.BookGround
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookCoherence
variable {I C E H K T : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V)
  (tag : Assessment H Unit → K → T) (r : Profile) (scope : Assessment H Unit → Prop)
local notation "D" => data refs p
local notation "W" => World refs p T
local notation "A" => Assessment H Unit
local notation "M" => registry refs p (domain scope r)
local notation "L" => label refs p tag r
local notation "Req" => Subtype scope × I
local notation "Sol" => fits refs p tag r scope

def wrote (q : Req) (w : W) (k : K) (t : T) (v : V k) :=
  tag q.1.val k = t ∧ p.active q.2 q.1.val = true ∧
  ∃ x, pick refs p tag r w q.1.val (index refs q.2) = some x ∧
    Witness (localAt refs D (index refs q.2)).model
      (inputs refs D (assess q.1.val r) (index refs q.2)) x ∧ p.write q.2 x k = some v

theorem writer (xs : List (Req)) (k : K) (t : T) (law : V k → Prop)
    (alt : ∃ v, ¬ law v) (forced : forces refs p tag r scope xs k t law)
    (w : W) (ok : portion refs p tag r scope xs w) :
    ∃ q ∈ xs, wrote refs p tag r scope q w k t (w ⟨.inl k,t⟩) := by
  apply Classical.byContradiction
  intro absent
  obtain ⟨v,bad⟩ := alt
  let f : Fields K T V := fun j u => w ⟨.inl j,u⟩
  let empty : Partial K T V := fun _ _ => none
  let y := rebuild refs p w empty (fix f k t v)
  have change : y ⟨.inl k,t⟩ = v := by
    change fix f k t v k t = v
    simp [fix]
  apply bad
  rw [← change]
  apply forced
  intro q m on
  obtain ⟨x,e,a,g⟩ := ok q m on
  refine ⟨x,e,a,?_⟩
  intro j u hit
  change fix f k t v j (tag q.1.val j) = u
  unfold fix
  split
  · rename_i h
    subst j
    split
    · rename_i sameTag
      have eq := g k u hit
      change f k (tag q.1.val k) = u at eq
      rw [sameTag] at eq
      exact False.elim (absent ⟨q,m,sameTag,on,x,e,a,hit.trans (congrArg some eq.symm)⟩)
    exact g k u hit
  exact g j u hit

theorem shortest_exact (ok : ∀ b, scope b → validAt refs p b r)
    (k : K) (t : T) (law : V k → Prop) (alt : ∃ v, ¬ law v) :
    (∀ w, Sol w → law (w ⟨.inl k,t⟩)) ↔
      ∃ xs, shortest refs p tag r scope xs k t law ∧
        ∀ w, portion refs p tag r scope xs w →
          ∃ q ∈ xs, wrote refs p tag r scope q w k t (w ⟨.inl k,t⟩) := by
  rw [finite_reason _ _ _ _ _ ok]
  constructor
  · rintro ⟨xs,g⟩
    obtain ⟨ys,m⟩ := reduce _ _ _ _ _ _ _ _ _ g
    exact ⟨ys,m,writer _ _ _ _ _ _ _ _ _ alt m.1⟩
  rintro ⟨xs,m,_⟩
  exact ⟨xs,m.1⟩
end Obligations.Audit.BookGround
