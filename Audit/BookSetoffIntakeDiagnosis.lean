import Audit.BookSetoffIntakeVersions
namespace Obligations.Audit.BookSetoffIntake
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]

open Versions.Catalog
variable {I K : Type} [DecidableEq K]
variable (zs : I → Desk.Form P B) (held : I → Bool) (key : I → K) (files : I → Evidence P T)

inductive Objection (I : Type) where
  | document (i : I) (why : Fault)
  | conflict (i j : I)
  | catalog (i j : I)

def explains : Objection I → Prop
  | .document i why => inspect (zs i).fin (files i) = some why
  | .conflict i j => key i = key j ∧ (zs i).fin.assignment ≠ (zs j).fin.assignment
  | .catalog i j => Desk.test zs held sarbash i j = false

def diagnose (ids : List I) : Option (Objection I) :=
  match firstHit (fun i => (inspect (zs i).fin (files i)).map (Objection.document i)) ids with
  | some e => some e
  | none => firstHit (fun i => firstHit (fun j =>
      if key i = key j ∧ (zs i).fin.assignment ≠ (zs j).fin.assignment then some (.conflict i j)
      else if Desk.test zs held sarbash i j then none else some (.catalog i j)) ids) ids

private theorem found {A D : Type} {f : A → Option D} {xs : List A} {o : Option D}
    (h : firstHit f xs = o) :
    match o with
    | none => ∀ i ∈ xs, f i = none
    | some x => ∃ i ∈ xs, f i = some x := by
  have spec := hits f xs
  rw [h] at spec
  cases o <;> exact spec

theorem diagnosis (ids : List I) (cover : ∀ i, i ∈ ids) :
    match diagnose zs held key files ids with
    | none => solution zs held key files
    | some e => explains zs held key files e := by
  unfold diagnose
  generalize hd : firstHit _ ids = docs
  have prop := found hd
  cases docs with
  | some err =>
    obtain ⟨i,_,eq⟩ := prop
    cases h : inspect (zs i).fin (files i) with
    | none => simp [h] at eq
    | some why =>
      simp [h] at eq
      subst err
      exact h
  | none =>
    dsimp only
    generalize hp : firstHit _ ids = pairs
    have cases1 := found hp
    cases pairs with
    | some err =>
      obtain ⟨i,_,eq⟩ := cases1
      have cases2 := found eq
      obtain ⟨j,_,bad⟩ := cases2
      split at bad
      · rename_i clash
        cases bad
        exact clash
      split at bad
      · contradiction
      rename_i refused
      cases bad
      exact Bool.eq_false_iff.mpr refused
    | none =>
      apply (pairwise105 ..).mpr
      intro i j
      have eq := cases1 i (cover i)
      have cases2 := found eq
      have fine := cases2 j (cover j)
      have localOK := prop i (cover i)
      simp at localOK
      split at fine
      · contradiction
      rename_i agree
      split at fine
      · rename_i accepted
        simp only [test,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨⟨accepted,localOK⟩,fun same => Classical.byContradiction (fun diff => agree ⟨same,diff⟩)⟩
      contradiction

theorem diagnosis105 (ids : List I) (cover : ∀ i, i ∈ ids) :
    diagnose zs held key files ids = none ↔ archive zs held key files := by
  rw [← world105]
  have spec := diagnosis zs held key files ids cover
  cases h : diagnose zs held key files ids <;> rw [h] at spec
  · exact ⟨fun _ => spec,fun _ => rfl⟩
  rename_i err
  refine ⟨by intro impossible; contradiction,fun ok => False.elim ?_⟩
  cases err with
  | document i why =>
    have e := (supported_exact _ _).mpr (ok.2.1 i)
    exact Option.noConfusion (e.symm.trans spec)
  | conflict i j =>
    exact spec.2 ((index_exact _ _).mp ok.2.2 i j spec.1)
  | catalog i j =>
    exact Bool.noConfusion (((Desk.total _ _ _).mp ok.1 i j).symm.trans spec)
end Obligations.Audit.BookSetoffIntake
