import Audit.BookOrderCompactChoice
namespace Obligations.Audit.FiniteConsistency

variable {I Q A : Type}
def permitted (options : I → List A) (f : I → A) := ∀ i, f i ∈ options i
def agreesOn (ls : List I) (f g : I → A) := ∀ i ∈ ls, f i = g i
def closedRule (options : I → List A) (rule : Q → (I → A) → Prop) :=
  ∀ q f, permitted options f → ¬ rule q f →
    ∃ ls, ∀ g, permitted options g → agreesOn ls f g → ¬ rule q g

def finiteTests (options : I → List A) (rule : Q → (I → A) → Prop) :=
  ∀ qs : List Q, ∃ f, permitted options f ∧ ∀ q ∈ qs, rule q f

theorem compact (options : I → List A) (rule : Q → (I → A) → Prop)
    (localFailure : closedRule options rule) :
    (∃ f, permitted options f ∧ ∀ q, rule q f) ↔ finiteTests options rule := by
  constructor
  · rintro ⟨f,p,h⟩ _
    exact ⟨f,p,fun q _ => h q⟩
  intro tests
  let W := {f : I → A // permitted options f}
  let check := fun q (w : W) => rule q w.val
  have empty : permits check [] := by
    intro qs
    obtain ⟨f,p,h⟩ := tests qs
    exact ⟨⟨f,p⟩,by simp [holds],h⟩
  obtain ⟨a,ok,m⟩ := maximal (permits check) empty
  have pick (i : I) := finitePick check a ok m (fun w => w.val i) (options i)
    (fun w => w.property i)
  let f := fun i => Classical.choose (pick i)
  have allow : permitted options f := fun i => (Classical.choose_spec (pick i)).1
  refine ⟨f,allow,?_⟩
  intro q
  apply Classical.byContradiction
  intro bad
  obtain ⟨ls,block⟩ := localFailure q f allow bad
  let pred := fun i (w : W) => w.val i = f i
  have incl : Within (ls.map pred) a := by
    intro p h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact (Classical.choose_spec (pick i)).2
  obtain ⟨w,h,k⟩ := ok _ incl [q]
  exact block w.val w.property (fun i n => (h _ (List.mem_map_of_mem pred n)).symm)
    (k _ (.head _))

theorem onFinite (options : I → List A) (rule : Q → (I → A) → Prop)
    (keys : Q → List I) (same : ∀ q f g, agreesOn (keys q) f g → rule q f → rule q g) :
    closedRule options rule := by
  intro q f _ h
  exact ⟨keys q,fun g _ e k => h (same q g f (fun i m => (e i m).symm) k)⟩

end Obligations.Audit.FiniteConsistency
