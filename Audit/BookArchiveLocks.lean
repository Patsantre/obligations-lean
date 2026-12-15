import Audit.BookArchivePolicy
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

def atKey (k : CourtId P) (i : I) :=
  if locked i then (load a (reqs i) profile).bind fun p =>
    if courtId p.q = k then some (decideAmount p.q p.wish) else none
  else none

def select : Policy P := fun k =>
  (ids.filterMap (atKey a reqs profile locked k)).head?.join

def check (f : Policy P) (i : I) :=
  (load a (reqs i) profile).any fun p =>
    !locked i || decide (f (courtId p.q) = decideAmount p.q p.wish)

def validate := ids.all (check a reqs profile locked (select a reqs profile locked ids))

def preserves (f : Policy P) :=
  ∃ ok, ∀ i, locked i = true →
    applyPolicy (trials a reqs profile ok) f i = originals a reqs profile ok i

theorem computed (cover : ∀ i, i ∈ ids) (f : Policy P) :
    ids.all (check a reqs profile locked f) = true ↔
      ∃ ok, ∀ i, locked i = true →
        f (courtKey (originals a reqs profile ok i)) = (originals a reqs profile ok i).penalty := by
  have law (ok : ∀ i, (load a (reqs i) profile).isSome = true) (i : I) :
      check a reqs profile locked f i = true ↔ (locked i = true →
        f (courtKey (originals a reqs profile ok i)) = (originals a reqs profile ok i).penalty) := by
    let d := recover a (reqs i) profile (ok i)
    have read := (input_exact a (reqs i) profile d.file.packet).mpr ⟨d,rfl⟩
    change _ ↔ (locked i = true → f (courtId d.file.start.court) = d.file.start.penalty)
    rw [d.file.matched.choice,d.file.matched.court,check,read]
    cases locked i <;> simp [Option.any]
  rw [List.all_eq_true]
  constructor
  · intro test
    have ok (i) : (load a (reqs i) profile).isSome = true := by
      have h := test i (cover i)
      cases e : load a (reqs i) profile <;> simp [check,e,Option.any] at h ⊢
    exact ⟨ok,fun i => (law ok i).mp (test i (cover i))⟩
  rintro ⟨ok,h⟩ i _
  exact (law ok i).mpr (h i)

theorem normalized (ok : ∀ i, (load a (reqs i) profile).isSome = true)
    (f : Policy P) (h : ∀ i, locked i = true →
      applyPolicy (trials a reqs profile ok) f i = originals a reqs profile ok i)
    (i j : I) (x : locked i = true) (y : locked j = true)
    (e : courtKey (originals a reqs profile ok i) = courtKey (originals a reqs profile ok j)) :
    (originals a reqs profile ok i).penalty = (originals a reqs profile ok j).penalty := by
  have val (k) := Events.selected (trials a reqs profile ok) f k
  have u := val i
  have v := val j
  rw [h i x] at u
  rw [h j y] at v
  rw [u,v,e,same_court a _ (supported a reqs profile ok) i j e]

end Obligations.Audit.BookFill.ArchiveIntake
