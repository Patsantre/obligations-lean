import Audit.BookPropagationRows
namespace Obligations.Audit.BookPropagation
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H R K : Type} {V : K → Type}
variable (refs : I → Reference C E)
  (t : BookColumns.Table refs H K V) (b : Assessment H Unit) (r : Profile)
local notation "D" => BookColumns.book refs t
local notation "A" => assess b r
local notation "Valid" => validAt refs (BookColumns.plan refs t) b r

variable (rows : I → List (Report K V)) (pref : Preference K V)

def checkFour :=
  ∀ i, BookPins.variableRow refs i →
    ∀ x ∈ rows i, respects (survives rows) x →
    ∀ y ∈ rows i, respects (survives rows) y → ∃ z ∈ rows i, refines pref.op x y z

theorem all_pairs (valid : Valid) (h : exactRows refs t b r rows)
    (test : checkFour refs rows pref) : pairs rows pref := by
  intro i x hx ax y hy ay
  by_cases variableRow : BookPins.variableRow refs i
  · exact test i variableRow x hx ax y hy ay
  have eq := single refs t b r rows valid h i variableRow x y hx hy
  subst y
  refine ⟨x,hx,?_⟩
  intro k v hit
  exact ⟨v,v,hit,hit,(pref.select k v v).elim id id⟩

theorem solve_at (valid : Valid) (h : exactRows refs t b r rows)
    (test : checkFour refs rows pref) (fallback : Outcome K V)
    (domain : Assessment H Profile → Prop) :
    (∃ z, Witness (registry refs (BookColumns.plan refs t) domain) A z) ↔ live rows := by
  constructor
  · rintro ⟨z,w⟩
    have common := RegistryIdentity.extract refs D domain A z w
    have accept := (BookColumns.joint refs t b r _).mp common
    exact necessary rows z.1 (fun i => (local_exact refs t b r rows h i _).mpr (accept i))
  intro pass
  obtain ⟨o,good,_⟩ := solve rows pref fallback pass
    (closed_of_pairs rows pref (all_pairs refs t b r rows pref valid h test))
  have common := (BookColumns.joint refs t b r o).mpr
    (fun i => (local_exact refs t b r rows h i _).mp (good i))
  obtain ⟨ys,w⟩ := (RegistryIdentity.exact refs D domain A o).mpr common
  exact ⟨(o,ys),w⟩

variable (scope : Assessment H Unit → Prop)
theorem unrestricted (fallback : Outcome K V)
    (valid : ∀ b, scope b → validAt refs (BookColumns.plan refs t) b r)
    (menus : Assessment H Unit → I → List (Report K V))
    (exact : ∀ b, scope b → exactRows refs t b r (menus b))
    (test : ∀ b, scope b → checkFour refs (menus b) pref) :
    works refs (BookColumns.plan refs t) scope r ↔ ∀ b, scope b → live (menus b) := by
  constructor
  · intro w x hx
    exact (solve_at refs t x r _ pref (valid x hx) (exact x hx) (test x hx) fallback
      (domain scope r)).mp (w.2 (assess x r) ⟨hx,rfl⟩)
  intro pass
  refine ⟨valid,?_⟩
  rintro ⟨u,c,k,v⟩ ⟨h,e⟩
  change v = r at e
  subst v
  let x : Assessment H Unit := ⟨u,c,k,()⟩
  exact (solve_at refs t x r _ pref (valid x h) (exact x h) (test x h) fallback
    (domain scope r)).mpr (pass x h)

end Obligations.Audit.BookPropagation
