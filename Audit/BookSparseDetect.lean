import Audit.BookSparseCache
import Audit.BookSparseMinimal
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

namespace Payments.Long
variable (n : Nat) [DecidableEq I] (ix : I → Nat) (ids : List I) (cover : ∀ i, i ∈ ids)
open BookChronology

theorem detect :
    fast (fileAt n ∘ ix) ids cover = some false ↔ ∀ m, m ≤ last n → ∃ i, ix i = m := by
  let k : Intake.Desk.Register := ⟨fun _ => none,fun _ => none⟩
  rw [fast_eq]
  have ok : verify (fileAt n ∘ ix) ids cover ≠ none := by
    intro h
    apply (missing _ _ cover).mp h
    exact ⟨part n ∘ ix,fun i => (parse_exact ..).mp (real n (ix i))⟩
  have yes := (verify_exact (fileAt n ∘ ix) ids cover Unit Unit k).trans (raw_exact n ix Unit Unit k)
  have no : verify (fileAt n ∘ ix) ids cover = some false ↔
      ¬verify (fileAt n ∘ ix) ids cover = some true := by
    cases e : verify (fileAt n ∘ ix) ids cover with
    | none => contradiction
    | some b => cases b <;> simp
  rw [no,yes]
  simp
end Payments.Long
end Obligations.Audit.BookFill.Sparse
