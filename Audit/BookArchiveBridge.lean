import Audit.BookArchiveObstruction
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

open Versions
variable (a : Archive P) (reqs : I → Request P B) (profile : Profile)
variable (locked : I → Bool) (ids : List I) (ok : ∀ i, (load a (reqs i) profile).isSome = true)
local notation "S" => originals a reqs profile ok
local notation "T" => trials a reqs profile ok
local notation "C" => books S

theorem validateSolution (cover : ∀ i, i ∈ ids) :
    validate a reqs profile locked ids = true ↔
      solution S (fun i => locked i = true) (links C) (historiesFrom C) B := by
  have made (i) : Produced B (S i) :=
    (representableSource _).mpr ⟨a,reqs i,recover _ _ _ (ok i),rfl⟩
  rw [solution_exact _ _ _ _ made ⟨_,Events.empty C⟩,lock105 _ _ _ _ _ cover]
  have read := supported a reqs profile ok
  constructor
  · rintro ⟨f,_,kept⟩
    let next := applyPolicy T f
    have frame (i) : Preserved (S i) (next i) := by
      let d := (recover a (reqs i) profile (ok i)).file
      exact (d.updated _ (selection _ d.data.input.2.1 (f (courtId d.packet.q))).1).1
    have joint := Events.all_choices T f
    unfold Events.joint at joint
    have law := ((Versions.linked105 next _ _ ⟨_,Events.empty _⟩).mp joint).1
    rw [court_frame S next frame,parts_frame S next frame] at law
    have facts := Events.facts a.journal C (fun i => (read i).payment)
    refine ⟨⟨?_,law.2⟩,low_ranges _ _ _ (lower_shared C facts)⟩
    have valid (i) : permitted S (fun j => locked j = true) i (next i).penalty := by
      refine ⟨?_,fun h => congrArg Source.penalty (kept i h)⟩
      rw [← (frame i).court]
      exact (next i).allowed
    exact fun i j e => ⟨_,valid i,(law.1 i j e).symm ▸ valid j⟩
  rintro ⟨⟨over,_⟩,_⟩
  let used := fun k => ∃ i, locked i = true ∧ courtKey (S i) = k
  letI : ∀ k, Decidable (used k) := fun _ => Classical.propDecidable _
  let f : Policy P := fun k => if h : used k then (S (Classical.choose h)).penalty else none
  refine ⟨f,ok,?_⟩
  intro i hi
  apply keep
  have yes : used (courtKey (S i)) := ⟨i,hi,rfl⟩
  dsimp only [f]
  rw [dif_pos yes]
  obtain ⟨hj,key⟩ := Classical.choose_spec yes
  have anchor (k) : anchored (S k) := (recover a (reqs k) profile (ok k)).file.matched.anchor
  have eq : courtRef (S (Classical.choose yes)) = courtRef (S i) := by
    apply Prod.ext
    · exact key
    change courtFacts (S (Classical.choose yes)) = courtFacts (S i)
    rw [anchor,anchor i,same_court a S read _ _ key]
  obtain ⟨_,x,y⟩ := over _ _ eq
  exact (x.2 hj).symm.trans (y.2 hi)

theorem validateDirect105 (cover : ∀ i, i ∈ ids) :
    validate a reqs profile locked ids = true ↔
      ∃ h, let src := originals a reqs profile h
           solution src (fun i => locked i = true) (links (books src)) (historiesFrom (books src)) B := by
  constructor
  · intro test
    obtain ⟨_,h,_⟩ := (lock105 _ _ _ _ _ cover).mp test
    exact ⟨h,(validateSolution _ _ _ _ _ h cover).mp test⟩
  rintro ⟨h,sol⟩
  exact (validateSolution _ _ _ _ _ h cover).mpr sol

theorem lockedContradiction (cover : ∀ i, i ∈ ids) (i j : I)
    (hi : locked i = true) (hj : locked j = true)
    (key : courtKey (S i) = courtKey (S j)) (diff : (S i).penalty ≠ (S j).penalty) :
    ¬ solution S (fun k => locked k = true) (links C) (historiesFrom C) B := by
  intro sol
  obtain ⟨f,_,h⟩ := (lock105 _ _ _ _ _ cover).mp ((validateSolution _ _ _ _ _ ok cover).mpr sol)
  exact diff (normalized _ _ _ _ ok f h i j hi hj key)

end Obligations.Audit.BookFill.ArchiveIntake
