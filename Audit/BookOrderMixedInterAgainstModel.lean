import Audit.BookOrderMixedInterAgainstJoint
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay
namespace Against
variable (f : File P) (mode : AssignedSetoff.Reading)
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "F" => fits ds policy vs edge rules
variable {V : Type} (view : Output P → Option V)

def resolves (r : Relation) (x : Output P) :=
  reliable f = true ∧ verified (input f mode (stamp (keys f) r)) x
local notation "R" => resolves f mode
def agrees (x y : Output P) := ∃ v, view x = some v ∧ view y = some v

def model : Model Unit Unit Relation Unit Relation (Output P) where
  admissible _ := True
  possible _ x := ∃ r, F r ∧ R r x
  derives _ r _ t := F r ∧ t = r
  satisfies x _ t := ∃ y, R t y ∧ agrees view x y
  gap _ _ := ∃ r, F r ∧ ¬ ∃ y v, R r y ∧ view y = some v

variable [DecidableEq V]
def same (x y : Output P) :=
  match view x,view y with
  | some i,some j => decide (i = j)
  | _,_ => false

theorem same_exact (x y : Output P) : same view x y = true ↔ agrees view x y := by
  cases h : view x <;> cases k : view y <;> simp [same,agrees,h,k,eq_comm]

def robust (db : Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J) :=
  checkBoth f mode (fun x => universal f mode (same view x) db log vs edge rules ids js)
    db log vs edge rules ids js

theorem robust105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) :
    robust f mode view a.journal rows vs edge rules ids js = some true ↔
      JointlyRealizable (model f mode ds policy vs edge rules view) := by
  simp only [robust,shared105 _ _ _ _ _ _ _ _ h ids js ci cj,supported,
    universal105 _ _ _ _ _ _ _ _ h ids js ci cj,everywhere,same_exact]
  constructor
  · rintro ⟨r,k,g,x,v,all⟩ _ _
    refine ⟨x,⟨r,k,g,v⟩,?_⟩
    rintro u _ t ⟨l,e⟩
    subst t
    obtain ⟨w,y,p,q⟩ := all u l
    exact ⟨y,⟨w,p⟩,q⟩
  intro joint
  obtain ⟨x,⟨r,k,g,v⟩,all⟩ := joint ⟨(),⟨0,0⟩,⟨0,0⟩,()⟩ trivial
  refine ⟨r,k,g,x,v,?_⟩
  intro u m
  obtain ⟨y,⟨w,p⟩,q⟩ := all u () u ⟨m,rfl⟩
  exact ⟨w,y,p,q⟩
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
