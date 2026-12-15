import Audit.RegistryLinkPrune

namespace Obligations.Audit.RegistryLinks
open Consistency Composition LocalVariants ParagraphFields RegistrySearch RegistryBranches RegistryExtension
variable {H R K I : Type} {V : K → Type}
variable [DecidableEq I] [∀ k, DecidableEq (V k)]
  (menu : I → List (Report K V)) (ids : List I) (keys : List K)
  (edges : List (Link I K)) (covers : ∀ i, i ∈ ids) (fields : ∀ k, k ∈ keys)

def feasible :=
  (scan menu (fun rs => if passes rs edges then some () else none)
    ids (fun _ _ => none)).isSome

theorem feasible_iff : feasible menu ids edges = true ↔
    ∃ rs : I → Report K V, (∀ i, rs i ∈ menu i) ∧ passes rs edges = true := by
  rw [feasible,scan_iff]
  constructor
  · rintro ⟨rs,m,_,ok⟩
    exact ⟨rs,fun i => m _ (covers i),by split at ok <;> first | assumption | contradiction⟩
  rintro ⟨rs,m,ok⟩
  exact ⟨rs,fun i _ => m i,fun i no => False.elim (no (covers i)),by simp [ok]⟩

variable [DecidableEq K] (fallback : Outcome K V)
  (u : I → Use H R K V) (domain : Assessment H R → Prop) (a : Assessment H R)
  [∀ i, Decidable ((u i).applies a)] (seed : ∀ i, Evidence (u i) a)
  (valid : ∀ i, validUse (u i) a)

def solve :=
  let rows := fun i => lines (u i) a (seed i)
  feasible rows ids (reduce rows ids keys)

theorem solve_iff : solve ids keys u a seed = true ↔
    ∃ out, Witness (RegistryModel.model u domain) a out := by
  let rows := fun i => lines (u i) a (seed i)
  change feasible rows ids (reduce rows ids keys) = true ↔ _
  rw [feasible_iff _ _ _ covers]
  constructor
  · rintro ⟨rs,m,p⟩
    obtain ⟨o,fit⟩ := (minimal rows ids keys covers fields fallback).1 rs m p
    have pass := (compatible_iff ids keys covers fields fallback rs).mpr ⟨o,fit⟩
    have verified := (prior_ok u a seed ids keys covers fields valid fallback rs m pass).1
    exact ⟨_,verified.1 fallback domain⟩
  rintro ⟨out,w⟩
  refine ⟨record u out,?_,agrees _ _ (recorded u domain a out w) _⟩
  intro i
  apply (member _ _ _ (valid i) _).mpr
  constructor
  · intro on
    obtain ⟨x,h,q,_⟩ := RegistryModel.projection _ _ _ _ w i on
    exact ⟨x,q,by simp [record,h]⟩
  intro off
  simp [record,(w.1 i).2 off]

theorem joint_iff [∀ t i, Decidable ((u i).applies t)]
    (evidence : ∀ t, domain t → ∀ i, Evidence (u i) t)
    (ok : ∀ t, domain t → ∀ i, validUse (u i) t) :
    JointlyRealizable (RegistryModel.model u domain) ↔
      ∀ t, ∀ h : domain t, solve ids keys u t (evidence t h) = true := by
  exact forall_congr' fun t => forall_congr' fun h =>
    (solve_iff ids keys covers fields fallback u domain t (evidence t h) (ok t h)).symm

end Obligations.Audit.RegistryLinks
