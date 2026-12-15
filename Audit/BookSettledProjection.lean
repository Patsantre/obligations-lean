import Audit.BookProceedsRevenue
namespace Obligations.Audit.BookSettled
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookCoherence BookGround
variable {I C E H K T : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V)
  (tag : Assessment H Unit → K → T) (r : Profile) (scope : Assessment H Unit → Prop)
  (keep : I → Bool)

def onlyApplicable : Plan refs H K V :=
  {p with active := fun i b => keep i && p.active i b,
          write := fun i x k => if keep i then p.write i x k else none}

local notation "G" => onlyApplicable refs p keep
local notation "M" => registry refs G (domain scope r)
local notation "Sol" => BookGround.fits refs G tag r scope

def checked :=
  (∃ b, scope b) ∧ (∀ b, scope b → ∀ i, (G).active i b = keep i) ∧
  (∀ b, scope b → validAt refs G b r) ∧ JointlyRealizable M ∧ Compatible M ∧
  (∃ w, Sol w ∧ complete refs G tag r scope w ∧ ∀ b, scope b → ∀ i,
    ((result refs G tag r w b).2 i).isSome = keep i ∧
    (keep i = false → ∀ x k, (G).write i x k = none) ∧
    (keep i = true → ∃ x, pick refs G tag r w b (index refs i) = some x ∧
      Witness (localAt refs (data refs G) (index refs i)).model
        (inputs refs (data refs G) (assess b r) (index refs i)) x ∧
      ∀ k v, p.write i x k = some v → publish refs G tag r scope w k (tag b k) = some v)) ∧
  ∀ k t (law : V k → Prop), (∃ v, ¬ law v) → (∀ w, Sol w → law (w ⟨.inl k,t⟩)) →
    ∃ xs, shortest refs G tag r scope xs k t law ∧
      (∃ w, portion refs G tag r scope xs w) ∧
      ∀ w, portion refs G tag r scope xs w →
        ∃ q ∈ xs, wrote refs G tag r scope q w k t (w ⟨.inl k,t⟩)

theorem project (old : certified refs p tag r scope) :
    checked refs p tag r scope keep := by
  obtain ⟨inh,active,ok,_,_,⟨w,h,_⟩,_⟩ := old
  have on (b) (hb : scope b) (i) : (G).active i b = keep i := by
    simp [onlyApplicable,active b hb i]
  have good : ∀ b, scope b → validAt refs G b r := by
    intro b hb i hi
    change (G).active i b = true at hi
    rw [on b hb] at hi
    obtain ⟨ad,uniq⟩ := ok b hb i (active b hb i)
    refine ⟨ad,fun x y u v eq => ?_⟩
    have e : p.write i x = p.write i y := uniq x y u v eq
    funext k
    change (if keep i then p.write i x k else none) = (if keep i then p.write i y k else none)
    rw [e]
  have sol : Sol w := by
    intro b hb i hi
    change (G).active i b = true at hi
    rw [on b hb] at hi
    obtain ⟨x,pickX,valid,ext⟩ := h b hb i (active b hb i)
    refine ⟨x,pickX,valid,fun k v hit => ext k v ?_⟩
    change (if keep i then p.write i x k else none) = some v at hit
    rw [if_pos hi] at hit
    exact hit
  have joint := (pointwise refs G tag r scope ⟨good,w,sol⟩).2
  refine ⟨inh,on,good,joint,joint_implies_compatible _ joint,⟨w,sol,robust refs G tag r scope w sol,?_⟩,?_⟩
  · intro b hb i
    cases e : keep i with
    | false =>
      refine ⟨?_,fun _ x k => ?_,by intro bad; contradiction⟩
      · simp [result,on b hb,e]
      simp [onlyApplicable,e]
    | true =>
      have hit := (on b hb i).trans e
      obtain ⟨x,eq,valid,_⟩ := sol b hb i hit
      change pick refs G tag r w b (index refs i) = some x at eq
      refine ⟨?_,by intro bad; contradiction,fun _ => ⟨x,eq,valid,?_⟩⟩
      · simp [result,hit,eq]
      intro k v posted
      exact (publish_exact refs G tag r scope w sol _ _ _).mpr
        ⟨b,hb,rfl,i,hit,x,eq,by simp [onlyApplicable,e,posted]⟩
  intro k t law alt bound
  obtain ⟨xs,g,hit⟩ := (shortest_exact _ _ _ _ _ good k t law alt).mp bound
  exact ⟨xs,g,⟨w,fun q _ => sol _ q.1.property q.2⟩,hit⟩

end Obligations.Audit.BookSettled
