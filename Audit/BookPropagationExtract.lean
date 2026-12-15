import Audit.BookPropagationWitness
namespace Obligations.Audit.BookPropagation
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H R K : Type} {V : K → Type}
variable [∀ k, DecidableEq (V k)]
variable (ids : List I) (keys : List K)

variable (rows : I → List (Report K V)) (start : Outcome K V)

def extract :=
  let rest := prune ids keys rows (bound rows ids)
  ((candidates rest start ids).filter (verify ids keys rows)).head?

theorem extracted (is : ∀ i, i ∈ ids) (ks : ∀ k, k ∈ keys) (o : Outcome K V)
    (h : extract ids keys rows start = some o) : ∀ i, fits rows i o := by
  apply (verify_exact ids keys rows is ks o).mp
  unfold extract at h
  dsimp only at h
  generalize eq : List.filter _ _ = xs at h
  cases xs with
  | nil => contradiction
  | cons a tail =>
    have e : a = o := Option.some.inj h
    subst a
    exact (List.mem_filter.mp (eq.symm ▸ (List.Mem.head tail) : o ∈
      (candidates (prune ids keys rows (bound rows ids)) start ids).filter
        (verify ids keys rows))).2

theorem extract_exact (is : ∀ i, i ∈ ids) (ks : ∀ k, k ∈ keys) :
    extract ids keys rows start ≠ none ↔ ∃ o, ∀ i, fits rows i o := by
  constructor
  · intro h
    cases e : extract ids keys rows start with
    | none => exact False.elim (h e)
    | some o => exact ⟨o,extracted ids keys rows start is ks o e⟩
  rintro ⟨target,w⟩
  let rest := prune ids keys rows (bound rows ids)
  have ok : ∀ i, fits rest i target := by
    intro i
    obtain ⟨x,m,e⟩ := w i
    exact ⟨x,(prune_exact ids keys rows is ks _ i x).mpr
      ⟨m,fun k v hv => e k v hv ▸ sound rows target w k _⟩,e⟩
  obtain ⟨o,hit,works,_⟩ := cover ids rest target ok start
  have good : ∀ i, fits rows i o := by
    intro i
    obtain ⟨x,m,e⟩ := works i (is i)
    exact ⟨x,((prune_exact ids keys rows is ks _ i x).mp m).1,e⟩
  have mem := List.mem_filter.mpr ⟨hit,(verify_exact ids keys rows is ks o).mpr good⟩
  change ((candidates rest start ids).filter (verify ids keys rows)).head? ≠ none
  generalize eq : List.filter _ _ = xs at mem ⊢
  cases xs with
  | nil => cases mem
  | cons => simp

end Obligations.Audit.BookPropagation
