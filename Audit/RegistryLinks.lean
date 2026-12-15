import Audit.RegistryConservative

namespace Obligations.Audit.RegistryLinks
open Consistency Composition LocalVariants ParagraphFields RegistrySearch RegistryBranches RegistryExtension
variable {H R K I : Type} {V : K → Type}

abbrev Link (I K : Type) := I × I × K

def pairs (ids : List I) (keys : List K) :=
  ids.bind fun i => ids.bind fun j => keys.map fun k => (i,j,k)

variable [∀ k, DecidableEq (V k)] (rs : I → Report K V)

def clash (e : Link I K) :=
  match rs e.1 e.2.2, rs e.2.1 e.2.2 with
  | some x,some y => decide (x ≠ y)
  | _,_ => false

def passes (edges : List (Link I K)) := edges.all fun e => !clash rs e

theorem clash_iff (i j : I) (k : K) :
    clash rs (i,j,k) = true ↔ ∃ x y, rs i k = some x ∧ rs j k = some y ∧ x ≠ y := by
  cases h : rs i k <;> cases g : rs j k <;> simp [clash,h,g]

theorem agrees (o : Outcome K V) (ok : ∀ i, extendsReport o (rs i))
    (edges : List (Link I K)) : passes rs edges = true := by
  apply List.all_eq_true.mpr
  rintro ⟨i,j,k⟩ _
  cases h : clash rs (i,j,k) with
  | false => rfl
  | true =>
    obtain ⟨x,y,hx,hy,ne⟩ := (clash_iff ..).mp h
    exact False.elim (ne ((ok i k x hx).symm.trans (ok j k y hy)))

variable (ids : List I) (keys : List K) (covers : ∀ i, i ∈ ids) (fields : ∀ k, k ∈ keys)
theorem complete (fallback : Outcome K V) (ok : passes rs (pairs ids keys) = true) :
    ∃ o, ∀ i, extendsReport o (rs i) := by
  letI (k : K) : Decidable (∃ v, ∃ i, rs i k = some v) := Classical.propDecidable _
  refine ⟨fun k => if h : ∃ v, ∃ i, rs i k = some v then h.choose else fallback k,?_⟩
  intro i k x hx
  have h : ∃ v, ∃ j, rs j k = some v := ⟨x,i,hx⟩
  simp only [dif_pos h]
  obtain ⟨j,hj⟩ := h.choose_spec
  have m : (j,i,k) ∈ pairs ids keys :=
    (member_bind ..).mpr ⟨j,covers j,(member_bind ..).mpr ⟨i,covers i,
      List.mem_map.mpr ⟨k,fields k,rfl⟩⟩⟩
  apply Classical.byContradiction
  intro ne
  have bad := (clash_iff rs j i k).mpr ⟨_,_,hj,hx,ne⟩
  have pass := List.all_eq_true.mp ok _ m
  simp at pass; exact Bool.noConfusion (bad.symm.trans pass)

end Obligations.Audit.RegistryLinks
