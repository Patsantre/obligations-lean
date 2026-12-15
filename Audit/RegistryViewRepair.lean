import Audit.RegistryViewCopies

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

open Paragraphs

def needs := ParagraphReview.paragraphs.filter fun p => !fixed p

theorem numbers : needs =
    [⟨.security,4⟩,⟨.security,11⟩,⟨.security,19⟩,⟨.security,21⟩] := rfl

theorem needed (p : Paragraph) : p ∈ needs ↔ fixed p = false := by
  simp [needs,List.mem_filter,ParagraphReview.covers]

variable (o : Outcome K V)

def agrees (r : Report (I × K) (fun p => V p.2)) :=
  (cross views keys).all fun p =>
    match r p with
    | none => true
    | some v => decide (o p.2 = v)

theorem agrees_iff (r : Report (I × K) (fun p => V p.2)) :
    agrees views keys o r = true ↔ extendsReport (repeatFields o) r := by
  constructor
  · intro pass p v h
    have read := List.all_eq_true.mp pass p (covered _ _ allViews fields p)
    rw [h] at read
    exact of_decide_eq_true read
  intro fit
  apply List.all_eq_true.mpr
  intro p _
  cases h : r p with
  | none => rfl
  | some v => exact decide_eq_true (fit p v h)

def failures := groups.filter fun g =>
  !fixed (u g).number && !(lines (u g) a (seed g)).any (agrees views keys o)

theorem failure_iff (g : G) :
    g ∈ failures u a seed groups views keys o ↔
      (u g).number ∈ needs ∧ ¬ accepts (u g) a (repeatFields o) := by
  have eq : (lines (u g) a (seed g)).any (agrees views keys o) = true ↔
      accepts (u g) a (repeatFields o) := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨r,m,pass⟩ on
      obtain ⟨x,w,same⟩ := ((member _ _ _ (valid g) _).mp m).1 on
      exact ⟨x,w,by rw [same]; exact (agrees_iff _ _ allViews fields o _).mp pass⟩
    intro acc
    by_cases active : (u g).applies a
    · obtain ⟨x,w,fit⟩ := acc active
      exact ⟨_,(member _ _ _ (valid g) _).mpr ⟨fun _ => ⟨x,w,rfl⟩,
        fun off => False.elim (off active)⟩,(agrees_iff _ _ allViews fields o _).mpr fit⟩
    exact ⟨fun _ => none,(member _ _ _ (valid g) _).mpr
      ⟨fun on => False.elim (active on),fun _ => rfl⟩,
      (agrees_iff _ _ allViews fields o _).mpr (by intro p v h; contradiction)⟩
  rw [failures,List.mem_filter,needed,← eq]
  cases (fixed (u g).number) <;> cases (lines (u g) a (seed g)).any (agrees views keys o) <;> simp [cover]

theorem repair_iff (i₀ : I) (before : ∃ answers,
    Witness (RegistryModel.model (copies u) domain) a (o,answers)) :
    failures u a seed groups views keys o = [] ↔
      ∃ locals, Witness (model u domain) a (o,locals) := by
  have bad := failure_iff u a seed groups views keys cover allViews fields valid o
  change _ ↔ ∃ locals, Witness (RegistryModel.model u domain) a (repeatFields o,locals)
  rw [RegistryModel.witness_iff]
  constructor
  · intro empty g
    cases f : fixed (u g).number with
    | false =>
      apply Classical.byContradiction
      intro no
      have m := (bad g).mpr ⟨(needed _).mpr f,no⟩
      rw [empty] at m
      contradiction
    | true =>
      have each := (RegistryModel.witness_iff _ _ _ _).mp before
      intro on
      obtain ⟨x,w,_⟩ := each (g,i₀) on
      refine ⟨x,w,?_⟩
      rintro ⟨i,k⟩
      obtain ⟨y,v,fit⟩ := each (g,i) on
      rw [fixed_rigid u a valid g f on x y w v]
      exact fit k
  intro all
  cases h : failures u a seed groups views keys o with
  | nil => rfl
  | cons g rest =>
    have m := (bad g).mp (by rw [h]; exact .head _)
    exact False.elim (m.2 (all g))

end Obligations.Audit.RegistryViews
