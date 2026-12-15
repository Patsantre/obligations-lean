import Audit.BookArchiveCertificate
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

variable (a : Archive P) (reqs : I → Request P B) (profile : Profile)
variable (locked : I → Bool)
def together (i j : I) :=
  match load a (reqs i) profile,load a (reqs j) profile with
  | some p,some q => !locked i || !locked j || compatible (some p) (some q)
  | _,_ => false

theorem pairCriterion : (∃ f, preserves a reqs profile locked f) ↔
    ∀ i j, together a reqs profile locked i j = true := by
  have law (ok : ∀ i, (load a (reqs i) profile).isSome = true) (i j : I) :
      together a reqs profile locked i j = true ↔ (locked i = true → locked j = true →
        courtKey (originals a reqs profile ok i) = courtKey (originals a reqs profile ok j) →
        (originals a reqs profile ok i).penalty = (originals a reqs profile ok j).penalty) := by
    let d := fun k => recover a (reqs k) profile (ok k)
    have read (k) := (input_exact a (reqs k) profile (d k).file.packet).mpr ⟨d k,rfl⟩
    change _ ↔ (_ → _ → courtId (d i).file.start.court = courtId (d j).file.start.court →
      (d i).file.start.penalty = (d j).file.start.penalty)
    rw [together,read i,read j,(d i).file.matched.court,(d j).file.matched.court,
      (d i).file.matched.choice,(d j).file.matched.choice]
    cases locked i <;> cases locked j <;> simp [compatible]
    by_cases h : courtId (d i).file.packet.q = courtId (d j).file.packet.q <;> simp [h]
  constructor
  · rintro ⟨f,ok,h⟩ i j
    exact (law ok i j).mpr (normalized _ _ _ _ ok f h i j)
  intro pairs
  have ok (i) : (load a (reqs i) profile).isSome = true := by
    have h := pairs i i
    cases e : load a (reqs i) profile <;> simp [together,e] at h ⊢
  let src := originals a reqs profile ok
  let used := fun k => ∃ i, locked i = true ∧ courtKey (src i) = k
  letI : ∀ k, Decidable (used k) := fun _ => Classical.propDecidable _
  let f : Policy P := fun k => if h : used k then (src (Classical.choose h)).penalty else none
  refine ⟨f,ok,?_⟩
  intro i x
  apply keep
  have h : used (courtKey (src i)) := ⟨i,x,rfl⟩
  change f (courtKey (src i)) = _
  dsimp only [f]
  rw [dif_pos h]
  obtain ⟨m,e⟩ := Classical.choose_spec h
  exact (law _ _ _).mp (pairs _ _) m x e

def conflicts (ids : List I) :=
  ids.bind fun i => (ids.filter (fun j => !(together a reqs profile locked i j))).map (fun j => (i,j))

theorem conflicts_exact (ids : List I) (cover : ∀ i, i ∈ ids) (i j : I) :
    (i,j) ∈ conflicts a reqs profile locked ids ↔ together a reqs profile locked i j = false := by
  rw [conflicts,Consistency.Composition.member_bind]
  constructor
  · rintro ⟨k,_,m⟩
    obtain ⟨l,h,e⟩ := List.mem_map.mp m
    cases e
    simpa using (List.mem_filter.mp h).2
  intro h
  exact ⟨i,cover i,List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨cover j,by simp [h]⟩,rfl⟩⟩

theorem noConflicts (ids : List I) (cover : ∀ i, i ∈ ids) :
    validate a reqs profile locked ids = true ↔ conflicts a reqs profile locked ids = [] := by
  rw [lock105 _ _ _ _ _ cover,pairCriterion]
  constructor
  · intro test
    cases e : conflicts a reqs profile locked ids with
    | nil => rfl
    | cons x xs =>
      have bad := (conflicts_exact _ _ _ _ _ cover x.1 x.2).mp (by rw [e]; exact .head _)
      rw [test] at bad
      contradiction
  intro e i j
  have h := conflicts_exact a reqs profile locked ids cover i j
  simpa [e] using h

end Obligations.Audit.BookFill.ArchiveIntake
