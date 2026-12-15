import Audit.BookEliminateReduction
namespace Obligations.Audit.BookEliminate
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {A : Type} (rel : A → A → Bool)

structure Rules (rel : A → A → Bool) : Prop where
  self : ∀ x, rel x x = true
  symm : ∀ x y, rel x y = true → rel y x = true

variable (r : List A) (rs : List (List A))
theorem pivot (law : Rules rel) :
    possible rel (r::rs) ↔ ∃ x ∈ r, possible rel (prune rel [x] rs) := by
  constructor
  · rintro ⟨P,c,_,h⟩
    obtain ⟨x,b,a⟩ := c _ (.head _)
    refine ⟨x,b,(prune_exact ..).mpr ⟨fun y => P y ∧ ∃ s ∈ rs, y ∈ s,?_,?_,?_⟩⟩
    · intro s u
      obtain ⟨y,g,f⟩ := c _ (.tail _ u)
      exact ⟨y,g,f,s,u,g⟩
    · exact fun y f => ⟨f.2,x,.head _,h _ a _ f.1⟩
    exact fun y f z g => h _ f.1 _ g.1
  rintro ⟨x,b,v⟩
  obtain ⟨P,c,m,h⟩ := (prune_exact ..).mp v
  have fits (y) (a : P y) : rel x y = true := by
    simpa using (m y a).2
  refine ⟨fun y => y = x ∨ P y,?_,?_,?_⟩
  · intro s u
    cases u with
    | head => exact ⟨x,b,Or.inl rfl⟩
    | tail _ u =>
      obtain ⟨y,g,f⟩ := c s u
      exact ⟨y,g,Or.inr f⟩
  · rintro y (rfl|a)
    · exact ⟨r,.head _,b⟩
    obtain ⟨s,g,f⟩ := (m _ a).1
    exact ⟨s,.tail _ g,f⟩
  rintro y (rfl|a) z (rfl|g)
  · exact law.self _
  · exact fits _ g
  · exact law.symm _ _ (fits _ a)
  exact h _ a _ g

theorem guarded (law : Rules rel) (gate : guard rel r rs = true) :
    possible rel (r::rs) ↔ possible rel (prune rel r rs) := by
  rw [pivot _ _ _ law,prune_exact]
  constructor
  · rintro ⟨x,b,v⟩
    obtain ⟨P,c,m,h⟩ := (prune_exact ..).mp v
    refine ⟨P,c,fun y a => ⟨(m _ a).1,x,b,?_⟩,h⟩
    simpa using (m y a).2
  rintro ⟨P,c,m,h⟩
  obtain ⟨s,u,e⟩ := (guard_exact ..).mp gate
  obtain ⟨y,b,a⟩ := c _ u
  obtain ⟨x,g,f⟩ := e y b (m y a).2
  refine ⟨x,g,(prune_exact ..).mpr ⟨P,c,?_,h⟩⟩
  intro z hit
  obtain ⟨t,j,k⟩ := (m z hit).1
  exact ⟨⟨t,j,k⟩,x,.head _,f t j z k (h y a z hit)⟩

end Obligations.Audit.BookEliminate
