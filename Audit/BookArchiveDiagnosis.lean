import Audit.BookArchiveConflict
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

variable (a : Archive P) (reqs : I → Request P B) (profile : Profile)
variable (locked : I → Bool) (ids : List I)

inductive Problem (I : Type) where
  | unloaded (i : I)
  | disagreement (i j : I)
  deriving DecidableEq

def report : List (Problem I) :=
  ((ids.filter (fun i => (load a (reqs i) profile).isNone)).map Problem.unloaded) ++
  (((conflicts a reqs profile locked ids).filter fun ij =>
    (load a (reqs ij.1) profile).isSome && (load a (reqs ij.2) profile).isSome).map
      (fun ij => Problem.disagreement ij.1 ij.2))

private theorem appendMem {X : Type} (x : X) (as bs : List X) :
    x ∈ as ++ bs ↔ x ∈ as ∨ x ∈ bs := by
  induction as with
  | nil => simp
  | cons y ys ih => simp [ih,or_assoc]

theorem unloaded_exact (cover : ∀ i, i ∈ ids) (i : I) :
    .unloaded i ∈ report a reqs profile locked ids ↔ ¬Nonempty (Input a (reqs i) profile) := by
  rw [← accepted_exact]
  simp only [report,appendMem,List.mem_map,List.mem_filter,Problem.unloaded.injEq]
  cases e : load a (reqs i) profile <;> simp [e,cover]

theorem disagreement_exact (cover : ∀ i, i ∈ ids) (i j : I) :
    .disagreement i j ∈ report a reqs profile locked ids ↔
      ∃ p q, represents a (reqs i) profile p ∧ represents a (reqs j) profile q ∧
        locked i = true ∧ locked j = true ∧ courtId p.q = courtId q.q ∧
          decideAmount p.q p.wish ≠ decideAmount q.q q.wish := by
  have aux : .disagreement i j ∈ report a reqs profile locked ids ↔
      (i,j) ∈ conflicts a reqs profile locked ids ∧
      (load a (reqs i) profile).isSome = true ∧ (load a (reqs j) profile).isSome = true := by
    simp only [report,appendMem,List.mem_map,List.mem_filter,Bool.and_eq_true]
    constructor
    · rintro (⟨k,_,e⟩|⟨⟨x,y⟩,m,e⟩)
      · contradiction
      cases e
      exact m
    exact fun h => .inr ⟨(i,j),h,rfl⟩
  rw [aux,conflicts_exact _ _ _ _ _ cover]
  simp only [← ArchiveIntake.load_exact,together]
  cases load a (reqs i) profile <;> cases load a (reqs j) profile <;>
    simp [compatible,and_assoc]

theorem clean (cover : ∀ i, i ∈ ids) :
    report a reqs profile locked ids = [] ↔ validate a reqs profile locked ids = true := by
  rw [noConflicts _ _ _ _ _ cover]
  constructor
  · intro h
    have ok (i) := (accepted_exact ..).mpr (Classical.byContradiction fun no =>
      (show Problem.unloaded i ∉ report a reqs profile locked ids by simp [h])
        ((unloaded_exact _ _ _ _ _ cover i).mpr no))
    cases e : conflicts a reqs profile locked ids with
    | nil => rfl
    | cons x xs =>
      have m : Problem.disagreement x.1 x.2 ∈ report a reqs profile locked ids :=
        List.mem_append_of_mem_right _ (List.mem_map.mpr ⟨x,List.mem_filter.mpr
          ⟨by rw [e]; exact .head _,by simp [ok]⟩,rfl⟩)
      rw [h] at m
      cases m
  intro e
  have ok := (noConflicts _ _ _ _ _ cover).mpr e
  obtain ⟨_,h,_⟩ := (lock105 _ _ _ _ _ cover).mp ok
  have nil : ids.filter (fun i => (load a (reqs i) profile).isNone) = [] := by
    clear cover e ok
    induction ids with
    | nil => rfl
    | cons i xs ih =>
      have x := h i
      cases y : load a (reqs i) profile <;> simp [y] at x
      simp [List.filter,y,ih]
  simp [report,e,nil]

end Obligations.Audit.BookFill.ArchiveIntake
