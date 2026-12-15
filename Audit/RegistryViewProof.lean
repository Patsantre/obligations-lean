import Audit.RegistryViewSearch

namespace Obligations.Audit.RegistryViews
open Consistency Composition LocalVariants ParagraphFields RegistrySearch RegistryBranches RegistryExtension
variable {G I H R K : Type} {V : K → Type}
variable (u : G → Use H R (I × K) (fun p => V p.2))
  (domain : Assessment H R → Prop) (a : Assessment H R)
variable [∀ g, Decidable ((u g).applies a)] (seed : ∀ g, Evidence (u g) a)
  [DecidableEq G] [∀ k, DecidableEq (V k)]
  (groups : List G) (views : List I) (keys : List K)
  (cover : ∀ g, g ∈ groups) (allViews : ∀ i, i ∈ views) (fields : ∀ k, k ∈ keys)
  (valid : ∀ g, validUse (u g) a) (fallback : Outcome K V)

theorem extracted (out : Result u) (w : Witness (model u domain) a out) :
    fits u a seed (record u (expand u out)) := by
  have full := (witness u domain a out).mp w
  constructor
  · intro g
    apply (member _ _ _ (valid g) _).mpr
    constructor
    · intro on
      obtain ⟨x,hit,localOk,_⟩ := RegistryModel.projection _ _ _ _ full g on
      exact ⟨x,localOk,by simp [record,hit]⟩
    intro off
    simp [record,(full.1 g).2 off]
  exact ⟨out.1,fun p k => recorded u domain a (expand u out) full p.1 (p.2,k)⟩

def solve := (search u a seed groups views keys).map (recover u a seed groups views keys fallback)

theorem sound (out : Result u) (ok : solve u a seed groups views keys fallback = some out) :
    Witness (model u domain) a out := by
  unfold solve at ok
  cases h : search u a seed groups views keys with
  | none => rw [h] at ok; contradiction
  | some rs =>
    rw [h] at ok
    cases ok
    exact (recovered u domain a seed groups views keys cover allViews fields valid fallback rs
      (found u a seed groups views keys cover allViews fields fallback rs h)).1

theorem solve_iff :
    (solve u a seed groups views keys fallback).isSome = true ↔
      ∃ out, Witness (model u domain) a out := by
  constructor
  · cases h : solve u a seed groups views keys fallback with
    | none => intro h; contradiction
    | some out =>
      exact fun _ => ⟨out,sound u domain a seed groups views keys cover allViews fields valid fallback out h⟩
  rintro ⟨out,w⟩
  have hit := (search_iff u a seed groups views keys cover allViews fields fallback).mpr
    ⟨_,extracted u domain a seed valid out w⟩
  unfold solve
  cases h : search u a seed groups views keys with
  | none => rw [h] at hit; contradiction
  | some _ => rfl

theorem universal [∀ t g, Decidable ((u g).applies t)]
    (evidence : ∀ t, domain t → ∀ g, Evidence (u g) t)
    (ok : ∀ t, domain t → ∀ g, validUse (u g) t) :
    JointlyRealizable (model u domain) ↔
      ∀ t, ∀ h : domain t, (solve u t (evidence t h) groups views keys fallback).isSome = true :=
  forall_congr' fun t => forall_congr' fun h =>
    (solve_iff u domain t (evidence t h) groups views keys cover allViews fields (ok t h) fallback).symm

end Obligations.Audit.RegistryViews
