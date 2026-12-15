import Audit.BookPropagationScope
namespace Obligations.Audit.BookPropagation
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H R K : Type} {V : K → Type}
variable (rows : I → List (Report K V))

variable (pref : Preference K V)

def mergeable (i : I) := ∀ x ∈ rows i, respects (survives rows) x →
    ∀ y ∈ rows i, respects (survives rows) y → ∃ z ∈ rows i, refines pref.op x y z

def restricts (branch : I → List (Report K V)) :=
  ∀ i, (mergeable rows pref i → branch i = rows i) ∧
    (¬ mergeable rows pref i → ∃ x ∈ rows i, branch i = [x])

theorem sub {branch : I → List (Report K V)} (ok : restricts rows pref branch)
    (i : I) (x : Report K V) (m : x ∈ branch i) : x ∈ rows i := by
  by_cases h : mergeable rows pref i
  · rw [(ok i).1 h] at m
    exact m
  obtain ⟨y,hit,eq⟩ := (ok i).2 h
  simp [eq] at m
  exact m.symm ▸ hit

theorem smaller {branch : I → List (Report K V)} (ok : restricts rows pref branch)
    (n : Nat) (k : K) (v : V k) (h : round branch n k v) : round rows n k v := by
  induction n generalizing k with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih _ _ h.1,?_⟩
    intro i
    obtain ⟨x,m,ax,p⟩ := h.2 i
    exact ⟨x,sub rows pref ok i x m,fun j u e => ih j u (ax j u e),p⟩

theorem closed_branch {branch : I → List (Report K V)} (ok : restricts rows pref branch) :
    pairs branch pref := by
  have lift (x) (h : respects (survives branch) x) : respects (survives rows) x :=
    fun k v e n => smaller rows pref ok n k v (h k v e n)
  intro i x hx ax y hy ay
  by_cases h : mergeable rows pref i
  · rw [(ok i).1 h] at hx hy ⊢
    exact h x hx (lift x ax) y hy (lift y ay)
  obtain ⟨z,_,eq⟩ := (ok i).2 h
  simp [eq] at hx hy
  subst x
  subst y
  refine ⟨z,by rw [eq]; exact .head _,?_⟩
  intro k v e
  exact ⟨v,v,e,e,(pref.select k v v).elim id id⟩

theorem branch_exact (fallback : Outcome K V) :
    (∃ o, ∀ i, fits rows i o) ↔ ∃ branch, restricts rows pref branch ∧ live branch := by
  constructor
  · rintro ⟨o,h⟩
    letI := Classical.propDecidable
    let branch := fun i => if mergeable rows pref i then rows i else [Classical.choose (h i)]
    have hit (i) := Classical.choose_spec (h i)
    refine ⟨branch,fun i => ⟨fun ok => if_pos ok,fun no => ⟨_,(hit i).1,if_neg no⟩⟩,?_⟩
    apply necessary branch o
    intro i
    simp only [fits,branch]
    split
    · exact h i
    exact ⟨_,.head _,(hit i).2⟩
  rintro ⟨branch,ok,pass⟩
  obtain ⟨o,h,_⟩ := solve branch pref fallback pass
    (closed_of_pairs branch pref (closed_branch rows pref ok))
  refine ⟨o,?_⟩
  intro i
  obtain ⟨x,m,e⟩ := h i
  exact ⟨x,sub rows pref ok i x m,e⟩

end Obligations.Audit.BookPropagation
