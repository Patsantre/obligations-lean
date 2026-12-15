import Audit.BookPropagationEvidence
namespace Obligations.Audit.BookPropagation
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H R K : Type} {V : K → Type}
variable (refs : I → Reference C E)
  (t : BookColumns.Table refs H K V) (b : Assessment H Unit) (r : Profile)
local notation "D" => BookColumns.book refs t
local notation "A" => assess b r
local notation "Valid" => validAt refs (BookColumns.plan refs t) b r


theorem seeds_exist (valid : Valid) : Nonempty (Seeds refs t b r) :=
  ⟨fun i => Classical.choice
    (RegistrySearch.evidence_exists (row refs D i) A (valid i))⟩

variable {J : Type} [DecidableEq (Paragraph × J)] [∀ k, DecidableEq (V k)]
variable (whereAt : Paragraph → J → Address C E)
  (table : BookColumns.Table (refsAt whereAt) H K V)
  (scope : Assessment H Unit → Prop)
  (js : List J) (keys : List K)

theorem finite_book105 (jsAll : ∀ j, j ∈ js) (ks : ∀ k, k ∈ keys)
    (pref : Preference K V) (fallback : Outcome K V)
    (valid : ∀ x, scope x → validAt _ (BookColumns.plan _ table) x sarbash)
    (seed : ∀ x, scope x → Seeds _ table x sarbash) :
    works _ (BookColumns.plan _ table) scope sarbash ↔
      ∀ x, ∀ h : scope x, decideRows (block js) keys
        (reports _ table x sarbash (seed x h)) pref.op = true := by
  have full : ∀ i : Paragraph × J, i ∈ block js :=
    fun i => (BookReadings.member i.1 i.2 js).mpr (jsAll i.2)
  rw [BookColumns.compatible]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro h
  have ok := valid x h
  rw [and_iff_right ok,decide_exact _ _ _ full ks pref fallback]
  have exact := reports_exact _ table x sarbash (seed x h) ok
  exact exists_congr fun o => forall_congr' fun i =>
    (local_exact _ table x sarbash _ exact i o).symm

end Obligations.Audit.BookPropagation
