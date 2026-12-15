import Audit.RegistryLinkScan

namespace Obligations.Audit.RegistryLinks
open Consistency Composition LocalVariants ParagraphFields RegistrySearch RegistryBranches RegistryExtension
variable {H R K I : Type} {V : K → Type}

variable (u : I → Use H R K V) (domain : Assessment H R → Prop) (a : Assessment H R)
  [∀ i, Decidable ((u i).applies a)] (seed : ∀ i, Evidence (u i) a)
  [DecidableEq I] [∀ k, DecidableEq (V k)] (ids : List I) (keys : List K)
  (edges : List (Link I K)) (covers : ∀ i, i ∈ ids) (fields : ∀ k, k ∈ keys)
  (valid : ∀ i, validUse (u i) a) (fallback : Outcome K V)

def admissibleLocals (out : RegistryModel.Result u) := ∀ i,
  ((u i).applies a → ∃ x, out.2 i = some x ∧ Witness (RegistryModel.source u i).model
    ((u i).inputs a) x) ∧ (¬ (u i).applies a → out.2 i = none)

def adequate := ∀ out : RegistryModel.Result u, admissibleLocals u a out →
  passes (record u out) edges = true → ∃ o, Witness (RegistryModel.model u domain) a (o,out.2)

theorem precise :
    audit (fun i => lines (u i) a (seed i)) ids keys edges = none ↔
      adequate u domain a edges := by
  rw [exact _ ids keys edges covers fields fallback]
  constructor
  · intro ok out localOk pass
    have mem (i) : record u out i ∈ lines (u i) a (seed i) := by
      apply (member _ _ _ (valid i) _).mpr
      constructor
      · intro on
        obtain ⟨x,h,w⟩ := (localOk i).1 on
        exact ⟨x,w,by simp [record,h]⟩
      intro off
      simp [record,(localOk i).2 off]
    obtain ⟨o,fit⟩ := ok _ mem pass
    refine ⟨o,?_,?_⟩
    · intro i
      refine ⟨fun on => ?_,(localOk i).2⟩
      obtain ⟨x,h,w⟩ := (localOk i).1 on
      exact ⟨x,h,w.1,by simpa [record,h] using fit i⟩
    rintro _ _ _ ⟨i,n,c,f,rfl,rfl,on,rule,rfl⟩
    obtain ⟨x,h,w⟩ := (localOk i).1 on
    exact ⟨x,h,w.2 n c f rule⟩
  intro ok rs mem pass
  have facts (i) := (member _ _ _ (valid i) _).mp (mem i)
  let out : RegistryModel.Result u := (fallback,fun i =>
    if h : (u i).applies a then some ((facts i).1 h).choose else none)
  have good : admissibleLocals u a out := by
    intro i
    exact ⟨fun h => ⟨_,by simp only [out,dif_pos h],((facts i).1 h).choose_spec.1⟩,
      fun h => by simp [out,h]⟩
  have eq : record u out = rs := by
    funext i
    by_cases h : (u i).applies a
    · simpa [record,out,h] using ((facts i).1 h).choose_spec.2
    simp [record,out,h,(facts i).2 h]
  obtain ⟨o,w⟩ := ok out good (by rwa [eq])
  rw [← eq]
  exact ⟨o,recorded u domain a (o,out.2) w⟩

end Obligations.Audit.RegistryLinks
