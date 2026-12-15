import Audit.RegistryExtensionSearch

namespace Obligations.Audit.RegistryBranches
open Consistency Composition LocalVariants ParagraphFields RegistrySearch RegistryPaths
open RegistryExtension VariantEnumeration
variable {H R K I J : Type} {V : K → Type}

variable (u : Use H R K V) (a : Assessment H R)
variable [Decidable (u.applies a)] (seed : Evidence u a)

def lines : List (Report K V) :=
  if on : u.applies a then
    match h : solver u.number with
    | none => [u.encode (seed on ((fixed_iff _).mp h)).val]
    | some s => (s.run u.args (u.inputs a)).map u.encode
  else [fun _ => none]

theorem fixedOne (fix : fixed u.number = true) : (lines u a seed).length = 1 := by
  unfold lines
  split
  · split
    · rfl
    rename_i s h
    rw [(fixed_iff _).mpr fix] at h
    contradiction
  rfl

theorem member (valid : validUse u a) (line : Report K V) :
    line ∈ lines u a seed ↔
      (u.applies a → ∃ x, Witness (Paragraphs.instanceAt u.number u.args).model
        (u.inputs a) x ∧ u.encode x = line) ∧ (¬ u.applies a → line = fun _ => none) := by
  unfold lines
  split
  · rename_i on
    obtain ⟨ok,eq⟩ := valid on
    split
    · rename_i h
      let x := seed on ((fixed_iff _).mp h)
      constructor
      · intro m
        simp at m
        exact ⟨fun _ => ⟨x.val,x.property,m.symm⟩,fun off => False.elim (off on)⟩
      intro pair
      obtain ⟨y,w,rfl⟩ := pair.1 on
      have same := fixed_same _ ((fixed_iff _).mp h) _ _ _ _ ok w x.property
      simp only [List.mem_cons,List.not_mem_nil,or_false]; exact eq _ _ w x.property same
    · rename_i s h
      constructor
      · intro m
        obtain ⟨x,hit,rfl⟩ := List.mem_map.mp m
        exact ⟨fun _ => ⟨x,(s.exact _ _ ok x).mp hit,rfl⟩,fun off => False.elim (off on)⟩
      intro pair
      obtain ⟨y,w,rfl⟩ := pair.1 on
      exact List.mem_map.mpr ⟨y,(s.exact _ _ ok y).mpr w,rfl⟩
  rename_i off
  simp [off]

theorem localResult [∀ k, DecidableEq (V k)] (keys : List K)
    (fields : ∀ k, k ∈ keys) (valid : validUse u a)
    (line : Report K V) (hit : line ∈ lines u a seed) :
    RegistryWitness.Local u a line (RegistryWitness.recover keys u a seed line) := by
  have data := (member u a seed valid line).mp hit
  unfold RegistryWitness.recover
  split
  · rename_i on
    obtain ⟨x,w,rfl⟩ := data.1 on
    obtain ⟨ok,eq⟩ := valid on
    refine ⟨fun _ => ?_,fun off => False.elim (off on)⟩
    split
    · rename_i s h
      obtain ⟨y,m,r,e⟩ := RegistryWitness.recover_exact keys fields u.encode
        (s.run u.args (u.inputs a)) (u.encode x) (List.mem_map.mpr ⟨x,(s.exact _ _ ok x).mpr w,rfl⟩)
      exact ⟨y,r,(s.exact _ _ ok _).mp m,e⟩
    rename_i h
    let y := seed on ((fixed_iff _).mp h)
    exact ⟨y,rfl,y.property,eq _ _ y.property w
      (fixed_same _ ((fixed_iff _).mp h) _ _ _ _ ok y.property w)⟩
  rename_i off
  exact ⟨fun on => False.elim (off on),fun _ => ⟨rfl,data.2 off⟩⟩

end Obligations.Audit.RegistryBranches
