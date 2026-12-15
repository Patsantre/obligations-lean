import Audit.BookPropagation
namespace Obligations.Audit.BookPropagation
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H R K : Type} {V : K → Type}
variable (rows : I → List (Report K V))

theorem live_row (pass : live rows) (i : I) : ∃ x ∈ rows i, respects (survives rows) x := by
  obtain ⟨x,hit,all⟩ := persistent (rows i) (fun n => respects (round rows n))
    (fun _ _ le _ ok j u hu => decreases rows le j u (ok j u hu)) (fun n => pass n i)
  exact ⟨x,hit,fun j v hv n => all n j v hv⟩

theorem inhabited (fallback : Outcome K V) (pass : live rows) (k : K) :
    ∃ v, survives rows k v := by
  by_cases hit : ∃ v, survives rows k v
  · exact hit
  apply False.elim
  apply hit
  refine ⟨fallback k,?_⟩
  intro n
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih,?_⟩
    intro i
    obtain ⟨x,hx,ok⟩ := live_row rows pass i
    exact ⟨x,hx,fun j v hv => ok j v hv n,fun u hu => False.elim (hit ⟨u,ok k u hu⟩)⟩

def inside (o : Outcome K V) := ∀ k, survives rows k (o k)

theorem realize_value (o : Outcome K V) (h : inside rows o) (i : I)
    (k : K) : ∃ z, fits rows i z ∧ inside rows z ∧ z k = o k := by
  obtain ⟨x,hx,ok,agree⟩ := stable rows k _ (h k) i
  let z : Outcome K V := fun j => (x j).getD (o j)
  have ext : extendsReport z x := by
    intro j v hit
    simp [z,hit]
  refine ⟨z,⟨x,hx,ext⟩,?_,?_⟩
  · intro j
    cases e : x j with
    | none => simpa [z,e] using h j
    | some v => rw [ext j v e]; exact ok j v e
  cases e : x k with
  | none => simp [z,e]
  | some v => exact (ext k v e).trans (agree v e).symm

theorem finite_agreement (xs : List (Report K V)) (o : Outcome K V)
    (h : ∀ ks : List K, ∃ x ∈ xs, ∀ k ∈ ks, permits x k (o k)) :
    ∃ x ∈ xs, extendsReport o x := by
  induction xs with
  | nil => obtain ⟨_,bad,_⟩ := h []; cases bad
  | cons x xs ih =>
    by_cases ok : extendsReport o x
    · exact ⟨x,.head _,ok⟩
    obtain ⟨k,bad⟩ := Classical.not_forall.mp ok
    have tail (ks : List K) : ∃ y ∈ xs, ∀ j ∈ ks, permits y j (o j) := by
      obtain ⟨y,hit,hy⟩ := h (k::ks)
      rcases List.mem_cons.mp hit with rfl | m
      · exact False.elim (bad (hy k (.head _)))
      exact ⟨y,m,fun j hj => hy j (.tail _ hj)⟩
    obtain ⟨y,m,ok⟩ := ih tail
    exact ⟨y,.tail _ m,ok⟩

end Obligations.Audit.BookPropagation
