import Audit.RegistrySearch
import Audit.EvidenceCopies

namespace Obligations.Audit.RegistryCopies
open Consistency Composition LocalVariants ParagraphFields RegistryPaths RegistrySearch BinaryReports
open EvidenceCopies

def indexes : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (indexes n).map Fin.succ

theorem indexed (n : Nat) (i : Fin n) : i ∈ indexes n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i with
    | mk k h =>
      cases k with
      | zero => exact .head _
      | succ k =>
        exact .tail _ (List.mem_map.mpr ⟨⟨k,Nat.lt_of_succ_lt_succ h⟩,ih _,rfl⟩)

variable {D A W H R I K : Type} {V : K → Type}
  [DecidableEq D] [DecidableEq A] [DecidableEq W]
  (xs : Rows D A W) (encode : Entry D A W → Report K V)

def Monotone := ∀ x y, Covers y x → ∀ o : Outcome K V,
  extendsReport o (encode y) → extendsReport o (encode x)

abbrev Index := Sum I (Fin (compact xs).length)

variable (a : Assessment H R) (uses : I → Use H R K V)
  [∀ i, Decidable ((uses i).applies a)] (ids : List I) (keys : List K)
  (input : ∀ i, Evidence (uses i) a)

def allIds : List (Index (I := I) xs) :=
  ids.map Sum.inl ++ (indexes (compact xs).length).map Sum.inr

theorem cover (full : ∀ i, i ∈ ids) (j : Index (I := I) xs) : j ∈ allIds xs ids := by
  rw [allIds,ChoiceLossBook.mem_append]
  cases j with
  | inl i => exact .inl (List.mem_map.mpr ⟨i,full i,rfl⟩)
  | inr i => exact .inr (List.mem_map.mpr ⟨i,indexed _ i,rfl⟩)

def options : Index (I := I) xs → List (Pair K V)
  | .inl i => menu (uses i) a (input i)
  | .inr j => [fun _ => encode ((compact xs).get j)]

variable [DecidableEq I] [∀ k, DecidableEq (V k)]

def check := EvidenceCopies.check xs &&
  PathSearch.search (vertices (allIds xs ids)) keys (options xs encode a uses input) (allIds xs ids)

variable (domain : Assessment H R → Prop)

theorem exact (fallback : Outcome K V) (full : ∀ i, i ∈ ids) (fields : ∀ k, k ∈ keys)
    (valid : ∀ i, validUse (uses i) a) (mono : Monotone encode) :
    check xs encode a uses ids keys input = true ↔
      (∃ f, Fits xs f) ∧ ∃ out, Witness (RegistryModel.model uses domain) a out ∧
        ∀ x ∈ xs, extendsReport out.1 (encode x) := by
  have all := cover xs ids full
  rw [check,Bool.and_eq_true,check_exact,← consistent_iff,PathSearch.search,
    PathSearch.visit_iff _ _ _ (vertices_all _ all) fields]
  constructor
  · rintro ⟨ok,c,m,_,no⟩
    obtain ⟨o,h⟩ := (exact_criterion _ fallback).mpr no
    have accepted : ∀ i, accepts (uses i) a o := by
      intro i
      exact ((menu_exact _ _ (input i) (valid i)).1 o).mpr
        ⟨_,m (.inl i) (all _),h (.inl i)⟩
    obtain ⟨locals,w⟩ := (RegistryModel.witness_iff uses domain a o).mpr accepted
    refine ⟨ok,(o,locals),w,(preserves xs ok (fun x => extendsReport o (encode x))
      (fun x y e => mono x y e o)).mp ?_⟩
    intro x hx
    obtain ⟨j,rfl⟩ := List.get_of_mem hx
    obtain ⟨b,hb⟩ := h (.inr j)
    have one := m (.inr j) (all _)
    simp [options] at one
    change extendsReport o (c (.inr j) b) at hb
    rw [one] at hb
    exact hb
  · rintro ⟨ok,⟨o,locals⟩,w,docs⟩
    have accepted := (RegistryModel.witness_iff uses domain a o).mp ⟨locals,w⟩
    have each (j : Index (I := I) xs) :
        ∃ p ∈ options xs encode a uses input j, ∃ b, extendsReport o (p b) := by
      cases j with
      | inl i => exact ((menu_exact _ _ (input i) (valid i)).1 o).mp (accepted i)
      | inr j =>
        exact ⟨_,.head _,false,docs _ (source xs _ (List.get_mem _ j.val j.isLt))⟩
    obtain ⟨choice,h⟩ := Classical.axiomOfChoice each
    exact ⟨ok,choice,fun j _ => (h j).1,fun j no => False.elim (no (all j)),
      sound _ o (fun j => (h j).2)⟩

end Obligations.Audit.RegistryCopies
