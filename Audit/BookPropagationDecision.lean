import Audit.BookPropagationSearch
namespace Obligations.Audit.BookPropagation
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H R K : Type} {V : K → Type}
variable [∀ k, DecidableEq (V k)]
variable (ids : List I) (keys : List K)
variable (rows : I → List (Report K V))

variable [DecidableEq I]

def decideRows (op : Merge K V) :=
  scan ids keys rows &&
    (pairTest ids keys rows op || search (choicesAt ids keys rows op) (scan ids keys) ids rows)

theorem decide_exact (is : ∀ i, i ∈ ids) (ks : ∀ k, k ∈ keys)
    (pref : Preference K V) (fallback : Outcome K V) :
    decideRows ids keys rows pref.op = true ↔ ∃ o, ∀ i, fits rows i o := by
  simp only [decideRows,Bool.and_eq_true,Bool.or_eq_true,scan_exact ids keys _ is ks,
    pair_exact ids keys rows is ks pref,search_exact]
  constructor
  · rintro ⟨ok,h|⟨branch,mem,_,pass⟩⟩
    · obtain ⟨o,w,_⟩ := solve rows pref fallback ok (closed_of_pairs _ _ h)
      exact ⟨o,w⟩
    exact (branch_exact rows pref fallback).mpr
      ⟨branch,(choices_exact ids keys rows is ks pref branch).mp (fun i => mem i (is i)),pass⟩
  intro good
  obtain ⟨branch,ok,pass⟩ := (branch_exact rows pref fallback).mp good
  obtain ⟨o,w⟩ := good
  exact ⟨necessary rows o w,.inr ⟨branch,fun i _ =>
    (choices_exact ids keys rows is ks pref branch).mpr ok i,
    fun i no => False.elim (no (is i)),pass⟩⟩

theorem finite_registry (refs : I → Reference C E)
    (t : BookColumns.Table refs H K V) (r : Profile) (scope : Assessment H Unit → Prop)
    (menus : Assessment H Unit → I → List (Report K V))
    (valid : ∀ b, scope b → validAt refs (BookColumns.plan refs t) b r)
    (exact : ∀ b, scope b → exactRows refs t b r (menus b))
    (is : ∀ i, i ∈ ids) (ks : ∀ k, k ∈ keys)
    (pref : Preference K V) (fallback : Outcome K V) :
    works refs (BookColumns.plan refs t) scope r ↔
      ∀ b, scope b → decideRows ids keys (menus b) pref.op = true := by
  rw [BookColumns.compatible]
  apply forall_congr'
  intro b
  apply forall_congr'
  intro h
  rw [and_iff_right (valid b h),decide_exact _ _ _ is ks pref fallback]
  exact exists_congr fun o => forall_congr' fun i =>
    (local_exact refs t b r _ (exact b h) i o).symm

end Obligations.Audit.BookPropagation
