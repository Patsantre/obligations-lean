import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaAll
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
inductive Diagnosis where
  | impossible | gap | varies | determined
  deriving DecidableEq

variable (f : File P) (mode : AssignedSetoff.Reading) {V : Type} (view : Journal P → Option V)
def diagnose [DecidableEq V] (db : Events.Journal String P) (log : List (Notice String))
    (vs : I → Input P) (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J) :
    Option Diagnosis := do
  let existsOrder ← audit db log vs edge rules ids js
  if !existsOrder then return .impossible
  if !universal f mode (fun w => (view w).isSome) db log vs edge rules ids js then return .gap
  let ok ← robust f mode view db log vs edge rules ids js
  return if ok then .determined else .varies

variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "F" => fits ds policy vs edge rules
local notation "R" => resolves f mode
def available := ∀ r, F r → ∃ w v, R r w ∧ view w = some v
def varies := ∃ r u w y v t, F r ∧ F u ∧ R r w ∧ R u y ∧
  view w = some v ∧ view y = some t ∧ v ≠ t

theorem divergence (present : ∃ r, F r) (all : available f mode view ds policy vs edge rules) :
    ¬ JointlyRealizable (model f mode ds policy vs edge rules view) ↔
      varies f mode view ds policy vs edge rules := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro same
    apply no
    obtain ⟨r,k⟩ := present
    obtain ⟨w,v,g,e⟩ := all r k
    intro _ _
    refine ⟨w,⟨r,k,g⟩,?_⟩
    rintro u _ z ⟨fit,eq⟩
    subst z
    obtain ⟨y,t,h,j⟩ := all u fit
    have vt : v = t := Classical.byContradiction fun ne =>
      same ⟨r,u,w,y,v,t,k,fit,g,h,e,j,ne⟩
    exact ⟨y,h,v,e,vt.symm ▸ j⟩
  rintro ⟨r,u,w,y,v,t,k,fit,g,h,e,j,ne⟩ joint
  obtain ⟨x,_,each⟩ := joint ⟨(),⟨0,0⟩,⟨0,0⟩,()⟩ trivial
  obtain ⟨w',p,s,f₁,f₂⟩ := each r () r ⟨k,rfl⟩
  obtain ⟨y',q,z,f₃,f₄⟩ := each u () u ⟨fit,rfl⟩
  cases unique _ _ k.2.1 g p
  cases unique _ _ fit.2.1 h q
  exact ne (Option.some.inj (e.symm.trans (f₂.trans (f₁.symm.trans (f₃.trans (f₄.symm.trans j))))))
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
