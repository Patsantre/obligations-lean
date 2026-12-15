import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowJoint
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
namespace Pool
namespace Live
open Subsidiary (Portion)
namespace Split
namespace Round
namespace Agenda
namespace Funds
namespace Flow
variable (f : File P) (mode : AssignedSetoff.Reading)
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "F" => fits ds policy vs edge rules
variable {V : Type} (view : State P → Option V)

local notation "R" => resolves f mode
def agrees (x y : State P) := ∃ v, view x = some v ∧ view y = some v

def model : Model Unit Unit Relation Unit Relation (State P) where
  admissible _ := True
  possible _ x := ∃ r, F r ∧ R r x
  derives _ r _ t := F r ∧ t = r
  satisfies x _ t := ∃ y, R t y ∧ agrees view x y
  gap _ _ := ∃ r, F r ∧ ¬ ∃ y v, R r y ∧ view y = some v

variable [DecidableEq V]
def same (x y : State P) :=
  match view x,view y with
  | some i,some j => decide (i = j)
  | _,_ => false

theorem same_exact (x y : State P) : same view x y = true ↔ agrees view x y := by
  cases h : view x <;> cases k : view y <;> simp [same,agrees,h,k,eq_comm]

def robust (db : Events.Journal String P) (log : List (Notice String)) (vs : I → Input P)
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
  · rintro ⟨r,k,x,v,all⟩ _ _
    refine ⟨x,⟨r,k,v⟩,?_⟩
    rintro u _ t ⟨l,e⟩
    subst t
    obtain ⟨y,p,q⟩ := all u l
    exact ⟨y,p,q⟩
  intro joint
  obtain ⟨x,⟨r,k,v⟩,all⟩ := joint ⟨(),⟨0,0⟩,⟨0,0⟩,()⟩ trivial
  refine ⟨r,k,x,v,?_⟩
  intro u m
  obtain ⟨y,p,q⟩ := all u () u ⟨m,rfl⟩
  exact ⟨y,p,q⟩
end Flow
end Funds
end Agenda
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
