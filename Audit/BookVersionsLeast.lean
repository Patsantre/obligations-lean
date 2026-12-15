import Audit.BookVersionsValues
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

variable [DecidableEq I] (docs : I → Inputs) (link : I → I → Topic → Bool)
local notation "Rows" => menus docs link
local notation "Conn" => fun i j k => link i j k = true
variable (ids : List I) (cover : ∀ i, i ∈ ids)
local notation "Ks" => keys ids

def smallest : Sheet I := fun k => least (values docs link ids k)

theorem minimum_result (all : ∀ i, i ∈ ids) (pass : check docs link ids = true) :
    (∀ i, BookPropagation.fits Rows i (smallest docs link ids)) ∧
      ∀ k v, survives Rows k v → smallest docs link ids k ≤ v := by
  have good := (checked docs link ids all).mp pass
  obtain ⟨o,h,low⟩ := BookPropagation.solve Rows (minimum _) (fun _ => 0) good
    (closed_of_pairs _ _ (closed docs link))
  have ok : inside Rows o := sound Rows o h
  have le (k) (v) (hit : survives Rows k v) : o k ≤ v := by
    let z : Sheet I := fun j => if j = k then v else o j
    have hz : inside Rows z := by
      intro j
      dsimp only [z]
      split
      · next e => subst j; exact hit
      exact ok j
    have eq : min (o k) (z k) = o k := congrFun (low z hz) k
    simp only [z,if_pos rfl] at eq
    exact Nat.le_trans (Nat.le_of_eq eq.symm) (Nat.min_le_right ..)
  have eq : smallest docs link ids = o := by
    funext k
    exact least_eq _ _ ((values_exact docs link ids all k _).mpr (ok k))
      (fun u m => le _ _ ((values_exact docs link ids all k _).mp m))
  rw [eq]
  exact ⟨h,le⟩

def compute : Option (I → Choice) :=
  if check docs link ids then some (read (smallest docs link ids)) else none

theorem computed (all : ∀ i, i ∈ ids) {x : I → Choice} (h : compute docs link ids = some x) :
    consistent docs (Conn) x ∧ ∀ y, consistent docs (Conn) y →
      ∀ i k, value (docs i) (x i) k ≤ value (docs i) (y i) k := by
  unfold compute at h
  split at h
  · next pass =>
    cases h
    obtain ⟨ok,le⟩ := minimum_result docs link ids all pass
    refine ⟨read_ok docs link _ ok,?_⟩
    intro y hy i k
    rw [← (row_exact docs link _ i (ok i)).2 i k (.inl rfl)]
    exact le (i,k) _ (sound Rows _ (write_ok docs link y hy) (i,k))
  contradiction

theorem computed_iff :
    compute docs link ids ≠ none ↔ check docs link ids = true := by
  unfold compute
  split <;> simp_all

end Obligations.Audit.BookFill.Versions
