import Audit.BookProjectionBuild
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

def solve (facts : evidence refs t u r) (keys : List K) := patterns keys ((A) facts)

theorem completeKeys (keys : List K) (all : ∀ k, k ∈ keys) (pool : List (Report K V)) :
    detects pool keys := by
  rintro f _ g _ ⟨k,h⟩
  exact ⟨k,all k,h⟩

theorem registry105 (facts : evidence refs t u r) (valid : validAt refs T u r)
    (keys : List K) (cover : detects (((A) facts).bind id) keys)
    (scope : Assessment H Unit → Prop) (o : Outcome K V) :
    (∃ locals, Witness (registry refs T (domain scope r)) S (o,locals)) ↔
      describes (solve refs t u r facts keys) o := by
  unfold registry
  rw [RegistryIdentity.exact]
  exact outputs refs t u r _ keys (compute_exact refs t u r facts valid) cover o

theorem enough105 (facts : evidence refs t u r) (valid : validAt refs T u r) :
    ∃ keys : List K, keys.length ≤ (((A) facts).bind id).length * (((A) facts).bind id).length ∧
      ∀ o, common refs F S o ↔ describes (solve refs t u r facts keys) o := by
  obtain ⟨ks,le,c⟩ := finiteKeys (((A) facts).bind id)
  exact ⟨ks,le,outputs refs t u r _ ks (compute_exact refs t u r facts valid) c⟩

theorem anyKeys (facts : evidence refs t u r) (valid : validAt refs T u r) :
    (∃ o, common refs F S o) ↔ Nonempty (Outcome K V) ∧
      ∀ keys, solve refs t u r facts keys ≠ [] := by
  constructor
  · rintro ⟨o,h⟩
    refine ⟨⟨o⟩,?_⟩
    intro keys
    have localOK := (active_exact refs t u r _ (compute_exact refs t u r facts valid) o).mp h
    obtain ⟨xs,m,_⟩ := BookBasis.complete keys _ o localOK
    have b : join xs ∈ solve refs t u r facts keys := List.mem_map.mpr ⟨xs,m,rfl⟩
    intro e
    rw [e] at b
    cases b
  rintro ⟨full,h⟩
  obtain ⟨ks,_,exactRows⟩ := enough105 refs t u r facts valid
  obtain ⟨o,w⟩ := (nonempty_exact _ full).mpr (h ks)
  exact ⟨o,(exactRows o).mpr w⟩

theorem scope105 (scope : Assessment H Unit → Prop)
    (facts : ∀ b, scope b → evidence refs t b r) :
    works refs T scope r ↔ ∀ b, ∀ hb : scope b,
      validAt refs T b r ∧ Nonempty (Outcome K V) ∧
        ∀ ks, solve refs t b r (facts b hb) ks ≠ [] := by
  rw [BookColumns.compatible]
  exact forall_congr' fun b => forall_congr' fun hb => and_congr_right fun valid =>
    (exists_congr fun o => (BookColumns.joint refs t b r o).symm).trans
      (anyKeys refs t b r (facts b hb) valid)

end Obligations.Audit.BookProjection
