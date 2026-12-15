import Audit.RegistryBranchTrial

namespace Obligations.Audit.RegistryBranches
open Consistency Composition LocalVariants ParagraphFields RegistrySearch RegistryPaths
open RegistryExtension VariantEnumeration
variable {H R K I J : Type} {V : K → Type}
variable (old : I → Use H R K V) (added : J → Use H R K V)
variable (domain : Assessment H R → Prop) (a : Assessment H R)
variable [∀ i, Decidable ((old i).applies a)] [∀ j, Decidable ((added j).applies a)]
  (base : ∀ i, Evidence (old i) a) (extra : ∀ j, Evidence (added j) a)
  [DecidableEq I] [DecidableEq J] [∀ k, DecidableEq (V k)]
  (before : List I) (ids : List (Sum I J)) (keys : List K)
variable (fallback : Outcome K V)
  (covers : ∀ i, i ∈ before) (cover : ∀ t, t ∈ ids) (fields : ∀ k, k ∈ keys)
  (valid : ∀ i, validUse (old i) a) (ok : ∀ j, validUse (added j) a)

theorem verified (data : RegistryWitness.Record old)
    (got : counterexample old added a base extra before ids keys fallback = some data) :
    RegistryWitness.Verified a old data ∧
    ¬ extendible old added domain a (RegistryWitness.output old data fallback) := by
  obtain ⟨rs,mem,_,hit⟩ := scan_ok _ _ _ _ _ got
  unfold trial at hit
  dsimp only at hit
  split at hit <;> try contradiction
  rename_i pos
  cases hit
  obtain ⟨pass,fail⟩ := (Bool.and_eq_true ..).mp pos
  have good := (prior_ok old a base before keys covers fields valid fallback rs
    (fun i => mem _ (covers i)) pass).1
  refine ⟨good,fun yes => ?_⟩
  have found := (solve_iff old added domain a _ extra ids keys
    (good.1 fallback domain) ok cover fields).mpr yes
  simp [found] at fail

theorem sufficient (none : counterexample old added a base extra before ids keys fallback = Option.none)
    (prev : RegistryModel.Result old) (w : Witness (RegistryModel.model old domain) a prev) :
    extendible old added domain a prev := by
  let rs := record old prev
  have hit (i) : rs i ∈ lines (old i) a (base i) := by
    apply (member _ _ _ (valid i) _).mpr
    constructor
    · intro on
      obtain ⟨x,yes,q,_⟩ := RegistryModel.projection _ _ _ _ w i on
      exact ⟨x,q,by simp [rs,record,yes]⟩
    intro off
    simp [rs,record,(w.1 i).2 off]
  have pass := (compatible_iff before keys covers fields fallback rs).mpr
    ⟨prev.1,recorded old domain a prev w⟩
  obtain ⟨good,eq⟩ := prior_ok old a base before keys covers fields valid fallback rs hit pass
  let data := prior old a base before keys rs
  let out := RegistryWitness.output old data fallback
  have solved : (solve old added a out extra ids keys).isSome = true := by
    cases e : (solve old added a out extra ids keys).isSome with
    | true => rfl
    | false =>
      have bad : (counterexample old added a base extra before ids keys fallback).isSome = true := by
        apply (scan_iff _ _ _ _).mpr
        refine ⟨rs,fun i _ => hit i,fun i no => False.elim (no (covers i)),?_⟩
        unfold trial
        dsimp only
        dsimp only [out,data] at e
        simp [pass,e]
      rw [none] at bad
      contradiction
  have ww : Witness (RegistryModel.model old domain) a out := good.1 fallback domain
  have ext := (solve_iff old added domain a out extra ids keys ww ok cover fields).mp solved
  obtain ⟨o,kept,rest⟩ := (RegistryExtension.exact _ _ _ _ _ ww).mp ext
  refine (RegistryExtension.exact _ _ _ _ _ w).mpr ⟨o,fun i => ?_,rest⟩
  change extendsReport o (rs i)
  rw [← eq i]
  exact kept i

theorem exact :
    counterexample old added a base extra before ids keys fallback = none ↔
      ∀ prev, Witness (RegistryModel.model old domain) a prev →
        extendible old added domain a prev := by
  constructor
  · exact sufficient old added domain a base extra before ids keys fallback covers cover fields valid ok
  intro all
  cases e : counterexample old added a base extra before ids keys fallback with
  | none => rfl
  | some d =>
    obtain ⟨good,bad⟩ := verified old added domain a base extra before ids keys
      fallback covers cover fields valid ok d e
    exact False.elim (bad (all _ (good.1 fallback domain)))

end Obligations.Audit.RegistryBranches
