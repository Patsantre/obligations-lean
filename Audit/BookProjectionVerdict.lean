import Audit.BookProjectionTests
namespace Obligations.Audit.BookProjection
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookBasis
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {K : Type} {V : K → Type}

variable {C E H : Type}
  (refs : Paragraph × Unit → Reference C E)
  (t : BookColumns.Table refs H K V)
  (u : Assessment H Unit) (r : Profile)
local notation "T" => BookColumns.plan refs t
local notation "F" => BookColumns.book refs t
local notation "S" => assess u r

variable [∀ k, DecidableEq (V k)]
local notation "A" => fun facts => matrix refs t u (compute refs t u r facts)

inductive Verdict where
  | conflict | unique | multiple
  deriving DecidableEq

def classify (ps : List (Report K V)) (ks : List K) (trivial : K → Bool) :=
  if ps.isEmpty then Verdict.conflict
  else if single ps ks trivial then Verdict.unique else Verdict.multiple

theorem verdict105 (facts : evidence refs t u r) (valid : validAt refs T u r)
    (full : Nonempty (Outcome K V)) (ks : List K) (all : ∀ k, k ∈ ks)
    (trivial : K → Bool) (correct : ∀ k, trivial k = true ↔ Subsingleton (V k)) :
    let verdict := classify (solve refs t u r facts ks) ks trivial
    (verdict = .conflict ↔ ¬∃ o, common refs F S o) ∧
    (verdict = .unique ↔ ∃ o, common refs F S o ∧ ∀ y, common refs F S y → y = o) ∧
    (verdict = .multiple ↔ ∃ o y, common refs F S o ∧ common refs F S y ∧ o ≠ y) := by
  let ps := solve refs t u r facts ks
  have exactRows := compute_exact refs t u r facts valid
  have cover := completeKeys ks all (((A) facts).bind id)
  have per := outputs refs t u r _ ks exactRows cover
  have ne : (∃ o, common refs F S o) ↔ ps ≠ [] :=
    (exists_congr per).trans (nonempty_exact ps full)
  have one : single ps ks trivial = true ↔ _ :=
    single105 refs t u r _ ks exactRows cover full ks all trivial correct
  have empty : ps.isEmpty = true ↔ ps = [] := by cases ps <;> simp [List.isEmpty]
  have many : (∃ o y, common refs F S o ∧ common refs F S y ∧ o ≠ y) ↔
      ps ≠ [] ∧ ¬ single ps ks trivial = true := by
    constructor
    · rintro ⟨o,y,g,h,b⟩
      refine ⟨ne.mp ⟨o,g⟩,?_⟩
      intro v
      obtain ⟨z,_,e⟩ := one.mp v
      exact b ((e o g).trans (e y h).symm)
    rintro ⟨yes,no⟩
    obtain ⟨o,h⟩ := ne.mpr yes
    apply Classical.byContradiction
    intro absent
    exact no (one.mpr ⟨o,h,fun y g => Classical.byContradiction fun bad => absent ⟨y,o,g,h,bad⟩⟩)
  dsimp only
  rw [ne,← one,many]
  by_cases e : ps = []
  · simp [classify,show solve refs t u r facts ks = [] from e,e,single,List.isEmpty]
  have n := mt empty.mp e
  change (classify ps ks trivial = _ ↔ _) ∧ _
  unfold classify
  rw [if_neg n]
  cases single ps ks trivial <;> simp [e]

end Obligations.Audit.BookProjection
