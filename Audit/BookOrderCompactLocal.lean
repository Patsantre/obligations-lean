import Audit.BookOrderCompactProduct
namespace Obligations.Audit.FiniteConsistency

variable {I Q A : Type} (options : I → List A) (rule : Q → (I → A) → Prop)
    (keys : Q → List I)

def scope (qs : List Q) := qs.bind keys
theorem inScope (qs : List Q) (q : Q) (h : q ∈ qs) (i : I) (m : i ∈ keys q) :
    i ∈ scope keys qs := by
  induction qs with
  | nil => contradiction
  | cons x xs ih =>
    change i ∈ keys x ++ scope keys xs
    rcases List.mem_cons.mp h with rfl|e
    · exact List.mem_append_of_mem_left _ m
    exact List.mem_append_of_mem_right _ (ih e)

def supported := ∀ q f g, agreesOn (keys q) f g → rule q f → rule q g
def limited (ids : List I) (qs : List Q) :=
  ∃ f, (∀ i ∈ ids ++ scope keys qs, f i ∈ options i) ∧ ∀ q ∈ qs, rule q f

theorem finiteScope (same : supported rule keys) :
    (∃ f, permitted options f ∧ ∀ q, rule q f) ↔ ∀ ids qs, limited options rule keys ids qs := by
  constructor
  · rintro ⟨f,p,h⟩ _ _
    exact ⟨f,fun i _ => p i,fun q _ => h q⟩
  intro small
  have inhabited (i : I) : ∃ v, v ∈ options i := by
    obtain ⟨f,p,_⟩ := small [i] []
    exact ⟨_,p i (.head _)⟩
  apply (compact options rule (onFinite _ _ keys same)).mpr
  intro qs
  obtain ⟨f,p,h⟩ := small [] qs
  let _ := Classical.typeDecidableEq I
  let g := fun i => if i ∈ scope keys qs then f i else Classical.choose (inhabited i)
  refine ⟨g,?_,?_⟩
  · intro i
    dsimp only [g]
    split
    · exact p i (by assumption)
    exact Classical.choose_spec (inhabited i)
  intro q m
  refine same q f g ?_ (h q m)
  intro i n
  exact (if_pos (inScope keys qs q m i n)).symm

end Obligations.Audit.FiniteConsistency
