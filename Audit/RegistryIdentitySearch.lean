import Audit.RegistryIdentityGroup

namespace Obligations.Audit.RegistryIdentity
open Consistency Composition Paragraphs ParagraphSources ParagraphFields LocalVariants RegistrySearch
open Surety (Moment)
variable {I C E H R K : Type} {V : K → Type}
variable (refs : I → Reference C E) (d : Data refs H R K V)
  (domain : Assessment H R → Prop) (a : Assessment H R)
variable [DecidableEq C] [DecidableEq E] (ids : List I) (all : ∀ i, i ∈ ids)
  (valid : ∀ i, validUse (row refs d i) a)
variable [∀ k, DecidableEq (V k)] (keys : List K) (fields : ∀ k, k ∈ keys)
  (seed : ∀ s, Evidence (bundle refs d a ids s) a) (fallback : Outcome K V)

abbrev Packed := RegistryViews.Result (V := V) (bundle refs d a ids)

def unpack (out : Packed refs d a ids) : Result refs d :=
  (out.1,fun i => if d.active i a then out.2 (index refs i) else none)

theorem unpack_ok (out : Packed refs d a ids)
    (w : Witness (RegistryViews.model (V := V) (bundle refs d a ids) domain) a out) :
    Witness (model refs d domain) a (unpack refs d a ids out) := by
  apply assemble refs d domain a out.1 out.2
  intro s on
  have full := (RegistryViews.witness (V := V) _ _ _ _).mp w
  obtain ⟨x,hit,localOk,fit⟩ := RegistryModel.projection _ _ _ _ full s
    ((present_iff _ _ _ _ all s).mpr on)
  exact ⟨x,hit,localOk,(fits refs d a s x out.1).mp fit⟩

def solve :=
  (RegistryViews.solve (V := V) (bundle refs d a ids) a seed (groups refs ids) ids keys fallback).map
    (unpack refs d a ids)

theorem sound (out : Result refs d) (hit : solve refs d a ids keys seed fallback = some out) :
    Witness (model refs d domain) a out := by
  unfold solve at hit
  cases h : RegistryViews.solve (V := V) (bundle refs d a ids) a seed
      (groups refs ids) ids keys fallback with
  | none => rw [h] at hit; contradiction
  | some p =>
    rw [h] at hit
    cases hit
    exact unpack_ok refs d domain a ids all p (RegistryViews.sound (V := V)
      _ _ _ _ _ _ _ (cover refs ids all) all fields (groupedValid _ _ _ _ all valid) _ _ h)

theorem solve_iff :
    (solve refs d a ids keys seed fallback).isSome = true ↔
      ∃ out, Witness (model refs d domain) a out := by
  constructor
  · cases h : solve refs d a ids keys seed fallback with
    | none => intro h; contradiction
    | some out =>
      exact fun _ => ⟨out,sound refs d domain a ids all valid keys fields seed fallback out h⟩
  rintro ⟨⟨o,locals⟩,w⟩
  obtain ⟨x,h⟩ := (equivalent refs d domain a ids all o).mpr ⟨locals,w⟩
  have hit := (RegistryViews.solve_iff (V := V) (bundle refs d a ids) domain a seed
    (groups refs ids) ids keys (cover refs ids all) all fields
    (groupedValid _ _ _ _ all valid) fallback).mpr ⟨(o,x),h⟩
  unfold solve
  cases e : RegistryViews.solve (V := V) (bundle refs d a ids) a seed
      (groups refs ids) ids keys fallback with
  | none => rw [e] at hit; contradiction
  | some _ => rfl

theorem universal (ok : ∀ t, domain t → ∀ i, validUse (row refs d i) t)
    (proofs : ∀ t, domain t → ∀ s, Evidence (bundle refs d t ids s) t) :
    JointlyRealizable (model refs d domain) ↔
      ∀ t, ∀ h : domain t, (solve refs d t ids keys (proofs t h) fallback).isSome = true :=
  forall_congr' fun t => forall_congr' fun h =>
    (solve_iff refs d domain t ids all (ok t h) keys fields (proofs t h) fallback).symm

end Obligations.Audit.RegistryIdentity
