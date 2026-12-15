import Audit.RegistryLinks

namespace Obligations.Audit.RegistryLinks
open Consistency Composition LocalVariants ParagraphFields RegistrySearch RegistryBranches RegistryExtension
variable {H R K I : Type} {V : K → Type}
variable [DecidableEq I] [∀ k, DecidableEq (V k)]
  (menu : I → List (Report K V)) (ids : List I) (keys : List K)
  (edges : List (Link I K)) (covers : ∀ i, i ∈ ids) (fields : ∀ k, k ∈ keys)

def detect (rs : I → Report K V) :=
  if passes rs edges then PathWitness.first
    (fun e => if clash rs e then some (rs,e) else none) (pairs ids keys)
  else none

def audit := scan menu (detect ids keys edges) ids (fun _ _ => none)

def sufficient := ∀ rs : I → Report K V, (∀ i, rs i ∈ menu i) →
  passes rs edges = true → ∃ o, ∀ i, extendsReport o (rs i)

theorem found (rs : I → Report K V) (e : Link I K)
    (hit : audit menu ids keys edges = some (rs,e)) :
    (∀ i, rs i ∈ menu i) ∧ passes rs edges = true ∧ clash rs e = true := by
  obtain ⟨r,m,_,test⟩ := scan_ok _ _ _ _ _ hit
  unfold detect at test
  split at test <;> try contradiction
  rename_i pass
  obtain ⟨l,_,bad⟩ := PathWitness.first_ok _ _ _ test
  split at bad <;> try contradiction
  rename_i conflict
  cases bad
  exact ⟨fun i => m i (covers i),pass,conflict⟩

theorem exact (fallback : Outcome K V) :
    audit menu ids keys edges = none ↔ sufficient menu edges := by
  constructor
  · intro no rs mem pass
    apply complete rs ids keys covers fields fallback
    apply List.all_eq_true.mpr
    intro e m
    cases h : clash rs e with
    | false => rfl
    | true =>
      have bad : (audit menu ids keys edges).isSome = true := by
        apply (scan_iff _ _ _ _).mpr
        refine ⟨rs,fun i _ => mem i,fun i off => False.elim (off (covers i)),?_⟩
        rw [detect,if_pos pass,PathWitness.first_some,List.any_eq_true]
        exact ⟨e,m,by simp [h]⟩
      rw [no] at bad
      contradiction
  intro ok
  cases hit : audit menu ids keys edges with
  | none => rfl
  | some p =>
    obtain ⟨rs,e⟩ := p
    obtain ⟨m,pass,bad⟩ := found menu ids keys edges covers rs e hit
    obtain ⟨o,all⟩ := ok rs m pass
    have yes := agrees rs o all [e]
    simp [passes,bad] at yes

end Obligations.Audit.RegistryLinks
