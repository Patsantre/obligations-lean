import Audit.RegistryBranchScan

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

def compatible (rs : I → Report K V) :=
  before.all fun i => keys.all fun k =>
    match rs i k with
    | none => true
    | some x => decide (RegistryWitness.merge before rs k = some x)

variable (covers : ∀ i, i ∈ before) (fields : ∀ k, k ∈ keys)

theorem compatible_iff (fallback : Outcome K V) (rs : I → Report K V) :
    compatible before keys rs = true ↔ ∃ o, ∀ i, extendsReport o (rs i) := by
  constructor
  · intro pass
    refine ⟨PathWitness.complete fallback (RegistryWitness.merge before rs),?_⟩
    intro i k x val
    have test := List.all_eq_true.mp (List.all_eq_true.mp pass i (covers i)) k (fields k)
    rw [val] at test
    have eq : RegistryWitness.merge before rs k = some x := of_decide_eq_true test
    simp [PathWitness.complete,eq]
  rintro ⟨o,all⟩
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro k _
  cases h : rs i k with
  | none => rfl
  | some v => exact decide_eq_true ((RegistryWitness.merge_exact before rs covers o all k v).mpr ⟨i,h⟩)

def prior (rs : I → Report K V) : RegistryWitness.Record old :=
  ⟨RegistryWitness.merge before rs,fun i => RegistryWitness.recover keys (old i) a (base i) (rs i)⟩

def trial (fallback : Outcome K V) (rs : I → Report K V) :=
  let data := prior old a base before keys rs
  if compatible before keys rs &&
      !(RegistryExtension.solve old added a (RegistryWitness.output old data fallback)
        extra ids keys).isSome then some data else none

def counterexample (fallback : Outcome K V) :=
  scan (fun i => lines (old i) a (base i))
    (trial old added a base extra before ids keys fallback) before (fun _ _ => none)

variable (valid : ∀ i, validUse (old i) a) (fallback : Outcome K V)
  (rs : I → Report K V) (hit : ∀ i, rs i ∈ lines (old i) a (base i))

theorem prior_ok (pass : compatible before keys rs = true) :
    RegistryWitness.Verified a old (prior old a base before keys rs) ∧
    ∀ i, record old (RegistryWitness.output old (prior old a base before keys rs) fallback) i = rs i := by
  obtain ⟨o,all⟩ := (compatible_iff before keys covers fields fallback rs).mp pass
  have localOk (i) := localResult (old i) a (base i) keys fields (valid i) (rs i) (hit i)
  refine ⟨RegistryWitness.assemble a old before rs covers o all _ rfl localOk,?_⟩
  intro i
  change (match RegistryWitness.recover keys (old i) a (base i) (rs i) with
    | none => fun _ => none
    | some x => (old i).encode x) = rs i
  by_cases on : (old i).applies a
  · obtain ⟨x,yes,_,eq⟩ := (localOk i).1 on
    rw [yes]; exact eq
  obtain ⟨no,eq⟩ := (localOk i).2 on
  rw [no]; exact eq.symm

end Obligations.Audit.RegistryBranches
