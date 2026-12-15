import Audit.BookSparseCache
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}
namespace Payments.Chain
open BookChronology BookChronology.Tests

theorem bounded_summary (l width : Nat) (a : l ≤ 20) (b : width ≤ 20) :
    summaryOf out cut 13 [suit ⟨10,0⟩ l,suit cut width] = ⟨width,l,l⟩ := by
  change MProd.mk (0 + min width 20) (MProd.mk (max 0 (min l 20 - 0)) (0 + min l 20)) = _
  simp [Nat.min_eq_left a,Nat.min_eq_left b]

theorem read_item (tag l width : Nat) (a : l ≤ 20) (b : width ≤ 20) :
    parse (document tag l width) = some (item tag l width) := by
  apply (parse_exact ..).mpr
  obtain ⟨run,before,after,balance⟩ := raw
  refine ⟨out,100,40,20,run,before,after,by decide,?_,?_,balance,?_,rfl⟩
  · change 9 ≤ 12; decide
  · change 12 ≤ 13; decide
  simp only [document,item,bounded_summary l width a b]
  rfl

theorem direct [DecidableEq I] (tags lo width : I → Nat) (a : ∀ i, lo i ≤ 20) (b : ∀ i, width i ≤ 20) (ids : List I) (cover : ∀ i, i ∈ ids) :
    fast (fun i => document (tags i) (lo i) (width i)) ids cover =
      some (check (fun i => item (tags i) (lo i) (width i)) ids) := by
  let docs := fun i => document (tags i) (lo i) (width i)
  have yes : present docs ids = true :=
    List.all_eq_true.mpr (fun i _ => by simp [docs,read_item _ _ _ (a i) (b i)])
  have same : recovered docs ids cover yes = fun i => item (tags i) (lo i) (width i) := by
    funext i
    exact Option.some.inj (((parse_exact ..).mpr
      (read_exact docs ids cover yes i)).symm.trans (read_item _ _ _ (a i) (b i)))
  rw [fast_eq]
  change verify docs ids cover = _
  rw [verify,dif_pos yes,same]
end Payments.Chain
end Obligations.Audit.BookFill.Sparse
