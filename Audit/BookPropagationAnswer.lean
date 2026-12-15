import Audit.BookPropagationExtract
namespace Obligations.Audit.BookPropagation
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H R K : Type} {V : K → Type}
variable (refs : I → Reference C E)
  (t : BookColumns.Table refs H K V) (b : Assessment H Unit) (r : Profile)
local notation "D" => BookColumns.book refs t
local notation "A" => assess b r
local notation "Valid" => validAt refs (BookColumns.plan refs t) b r


variable {J : Type} [∀ k, DecidableEq (V k)]
variable (whereAt : Paragraph → J → Address C E)
  (table : BookColumns.Table (refsAt whereAt) H K V)
  (scope : Assessment H Unit → Prop)
  (js : List J) (keys : List K)

theorem extract_book105 (jsAll : ∀ j, j ∈ js) (ks : ∀ k, k ∈ keys)
    (fallback : Outcome K V)
    (valid : ∀ x, scope x → validAt _ (BookColumns.plan _ table) x sarbash)
    (seed : ∀ x, scope x → Seeds _ table x sarbash) :
    works _ (BookColumns.plan _ table) scope sarbash ↔
      ∀ x, ∀ h : scope x, extract (block js) keys
        (reports _ table x sarbash (seed x h)) fallback ≠ none := by
  have full : ∀ i : Paragraph × J, i ∈ block js :=
    fun i => (BookReadings.member i.1 i.2 js).mpr (jsAll i.2)
  rw [BookColumns.compatible]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro h
  have ok := valid x h
  rw [and_iff_right ok,extract_exact _ _ _ _ full ks]
  have exact := reports_exact _ table x sarbash (seed x h) ok
  exact exists_congr fun o => forall_congr' fun i =>
    (local_exact _ table x sarbash _ exact i o).symm

theorem universal_extraction (jsAll : ∀ j, j ∈ js) (ks : ∀ k, k ∈ keys)
    (fallback : Outcome K V) :
    (∀ x, scope x → ∀ us vs, completeTest whereAt (BookColumns.plan _ table) sarbash x us vs) ↔
      (∀ x, scope x → validAt _ (BookColumns.plan _ table) x sarbash) ∧
      ∀ x, scope x → ∀ seed : Seeds _ table x sarbash,
        extract (block js) keys (reports _ table x sarbash seed) fallback ≠ none := by
  rw [← all_paragraphs,BookColumns.compatible]
  have full : ∀ i : Paragraph × J, i ∈ block js :=
    fun i => (BookReadings.member i.1 i.2 js).mpr (jsAll i.2)
  constructor
  · intro h
    refine ⟨fun x hx => (h x hx).1,?_⟩
    intro x hx seed
    obtain ⟨ok,o,w⟩ := h x hx
    have ex := reports_exact _ table x sarbash seed ok
    exact (extract_exact _ _ _ _ full ks).mpr ⟨o,fun i =>
      (local_exact _ table x sarbash _ ex i o).mpr (w i)⟩
  rintro ⟨valid,pass⟩ x hx
  have ok := valid x hx
  obtain ⟨seed⟩ := seeds_exist _ table x sarbash ok
  have ex := reports_exact _ table x sarbash seed ok
  obtain ⟨o,w⟩ := (extract_exact _ _ _ _ full ks).mp (pass x hx seed)
  exact ⟨ok,o,fun i => (local_exact _ table x sarbash _ ex i o).mp (w i)⟩

namespace Filing

def amounts (cash : Nat) :=
  (extract Tests.both fields (records (BookFiling.sample cash)) (fun _ => 0)).map
    fun o => fields.map o

theorem accepted : amounts 5 = some [5,0,5,0] := by decide
theorem conflict : amounts 6 = none := by decide
end Filing
end Obligations.Audit.BookPropagation
