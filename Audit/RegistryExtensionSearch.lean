import Audit.RegistryExtensionProof
import Audit.RegistryWitness

namespace Obligations.Audit.RegistryExtension
open Consistency Composition LocalVariants ParagraphFields RegistrySearch
variable {H R K I J : Type} {V : K → Type}
variable (old : I → Use H R K V) (added : J → Use H R K V)
variable (domain : Assessment H R → Prop) (a : Assessment H R)
variable (prior : RegistryModel.Result old)
open RegistryPaths BinaryReports PathWitness
variable [∀ j, Decidable ((added j).applies a)] (seed : ∀ j, Evidence (added j) a)

def options : Sum I J → List (Pair K V)
  | .inl i => [fun _ => record old prior i]
  | .inr j => menu (added j) a (seed j)

theorem represents (ok : ∀ j, validUse (added j) a) (t : Sum I J) (o : Outcome K V) :
    requirement old added a prior t o ↔
      ∃ pair ∈ options old added a prior seed t, ∃ b, extendsReport o (pair b) := by
  cases t with
  | inl i => simp [requirement,options]
  | inr j => exact (menu_exact (added j) a (seed j) (ok j)).1 o

variable [DecidableEq I] [DecidableEq J] [∀ k, DecidableEq (V k)]
  (ids : List (Sum I J)) (keys : List K)

def build (choice : Sum I J → Pair K V) : RegistryWitness.Record (union old added) :=
  let chosen := select (PathSearch.reach (vertices ids) keys (graph choice)) ids
  let line := fun i => choice i (locate chosen i)
  let answers : (i : Sum I J) → Option (Input (union old added i))
    | .inl i => prior.2 i
    | .inr j => RegistryWitness.recover keys (added j) a (seed j) (line (.inr j))
  ⟨RegistryWitness.merge ids line,answers⟩

def solve :=
  (branch (vertices ids) keys (options old added a prior seed) ids
    (fun _ _ _ => none)).map (build old added a prior seed ids keys)

variable (w : Witness (RegistryModel.model old domain) a prior)
  (ok : ∀ j, validUse (added j) a) (cover : ∀ t, t ∈ ids) (fields : ∀ k, k ∈ keys)

theorem verified (data : RegistryWitness.Record (union old added))
    (got : solve old added a prior seed ids keys = some data) :
    RegistryWitness.Verified a (union old added) data ∧
      ∀ i, data.answers (.inl i) = prior.2 i := by
  unfold solve at got
  cases run : branch (vertices ids) keys (options old added a prior seed) ids
      (fun _ _ _ => none) with
  | none => rw [run] at got; contradiction
  | some choice =>
    rw [run] at got
    cases got
    let chosen := select (PathSearch.reach (vertices ids) keys (graph choice)) ids
    have result := PathWitness.realize _ _ _ ids cover fields (vertices_all ids cover)
      prior.1 choice run
    refine ⟨RegistryWitness.assemble a (union old added) ids
      (fun i => choice i (locate chosen i)) cover _ (fun i => (result i).2) _ rfl ?_,
      fun _ => rfl⟩
    rintro (i|j)
    · have eq : choice (.inl i) = fun _ => record old prior i := by
        simpa [options] using (result (.inl i)).1
      change RegistryWitness.Local (old i) a (choice (.inl i) (locate chosen (.inl i))) (prior.2 i)
      rw [eq]
      constructor
      · intro active
        obtain ⟨x,hit,localOk,_⟩ := RegistryModel.projection _ _ _ _ w i active
        exact ⟨x,hit,localOk,by rw [record,hit]⟩
      intro off
      exact ⟨(w.1 i).2 off,by rw [record,(w.1 i).2 off]⟩
    exact RegistryWitness.local_ok keys (added j) a (seed j) fields (ok j)
      (choice (.inr j)) (result (.inr j)).1 _

theorem solve_iff :
    (solve old added a prior seed ids keys).isSome = true ↔ extendible old added domain a prior := by
  constructor
  · intro h
    cases e : solve old added a prior seed ids keys with
    | none => rw [e] at h; contradiction
    | some data =>
      obtain ⟨verifiedData,same⟩ := verified old added domain a prior seed ids keys w ok cover fields _ e
      exact ⟨_,verifiedData.1 prior.1 domain,same⟩
  intro ext
  obtain ⟨o,all⟩ := (finite old added domain a prior w ok).mp ext ids
  obtain ⟨choice,h⟩ := Classical.axiomOfChoice fun i =>
    (represents old added a prior seed ok i o).mp (all i (cover i))
  have foundChoice := (PathSearch.visit_iff (vertices ids) keys (options old added a prior seed)
    (vertices_all ids cover) fields ids (fun _ _ _ => none)).mpr
    ⟨choice,fun i _ => (h i).1,fun i no => False.elim (no (cover i)),
      BinaryReports.sound _ o (fun i => (h i).2)⟩
  rw [← found] at foundChoice
  unfold solve
  cases hit : branch (vertices ids) keys (options old added a prior seed) ids
    (fun _ _ _ => none) with
  | none => rw [hit] at foundChoice; contradiction
  | some x => rfl

end Obligations.Audit.RegistryExtension
