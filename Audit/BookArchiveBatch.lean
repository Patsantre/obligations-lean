import Audit.BookArchiveJoint
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

variable (a : Archive P) (reqs : I → Request P B) (profile : Profile)
def compatible (x y : Option (Packet P B)) :=
  match x,y with
  | some p,some q => decide (courtId p.q = courtId q.q →
      decideAmount p.q p.wish = decideAmount q.q q.wish)
  | _,_ => false

def batch (ids : List I) :=
  let rows := ids.map fun i => load a (reqs i) profile
  rows.all fun x => rows.all (compatible x)

def success := ∃ ok, Events.joint (originals a reqs profile ok)

theorem allRequests : success a reqs profile ↔
    ∀ i j, compatible (load a (reqs i) profile) (load a (reqs j) profile) = true := by
  have fixed (ok : ∀ i, (load a (reqs i) profile).isSome = true) :
      Events.joint (originals a reqs profile ok) ↔
        ∀ i j, compatible (load a (reqs i) profile) (load a (reqs j) profile) = true := by
    let d := fun i => recover a (reqs i) profile (ok i)
    have read (i) := (input_exact a (reqs i) profile (d i).file.packet).mpr ⟨d i,rfl⟩
    rw [agreed]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    rw [read i,read j,compatible,decide_eq_true_iff]
    change (courtId (d i).file.start.court = courtId (d j).file.start.court →
      (d i).file.start.penalty = (d j).file.start.penalty) ↔ _
    rw [(d i).file.matched.court,(d j).file.matched.court,
      (d i).file.matched.choice,(d j).file.matched.choice]
  constructor
  · rintro ⟨ok,h⟩
    exact (fixed ok).mp h
  intro pairs
  have ok (i) : (load a (reqs i) profile).isSome = true := by
    have h := pairs i i
    cases e : load a (reqs i) profile <;> simp [e,compatible] at h ⊢
  exact ⟨ok,(fixed ok).mpr pairs⟩

theorem batch105 (ids : List I) (cover : ∀ i, i ∈ ids) :
    batch a reqs profile ids = true ↔ success a reqs profile := by
  rw [allRequests]
  simp only [batch,List.all_eq_true,List.mem_map]
  constructor
  · exact fun h i j => h _ ⟨i,cover i,rfl⟩ _ ⟨j,cover j,rfl⟩
  rintro h _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩
  exact h i j

end Obligations.Audit.BookFill.ArchiveIntake
