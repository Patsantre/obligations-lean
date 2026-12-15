import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundStart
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
variable (f : Docket P) (mode : AssignedSetoff.Reading) (x : Script P)
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "F" => fits ds policy vs edge rules
local notation "R" => resolves f mode
variable {V : Type} (observe : Journal P → V)
def view (z : Live.Report P) := (launch f x z).map observe

def stable :=
  ∃ r z w, F r ∧ R r z ∧ replay f x z w ∧
    ∀ u, F u → ∃ y v, R u y ∧ replay f x y v ∧ observe w = observe v

theorem rounds105 [DecidableEq V] (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) :
    robust f mode (view f x observe) a.journal rows vs edge rules ids js = some true ↔
      stable f mode x ds policy vs edge rules observe := by
  rw [robust105 f mode ds policy vs edge rules _ h ids js ci cj]
  constructor
  · intro joint
    obtain ⟨z,⟨r,k,l⟩,all⟩ := joint ⟨(),⟨0,0⟩,⟨0,0⟩,()⟩ trivial
    have someView := all r () r ⟨k,rfl⟩
    obtain ⟨_,_,_,val,_⟩ := someView
    cases t : launch f x z with
    | none => simp [view,t] at val
    | some w =>
      refine ⟨r,z,w,k,l,(launch_exact _ _ _ _ l).mp t,?_⟩
      intro u fit
      obtain ⟨y,g,o,i,j⟩ := all u () u ⟨fit,rfl⟩
      cases e : launch f x y with
      | none => simp [view,e] at j
      | some v =>
        refine ⟨y,v,g,(launch_exact _ _ _ _ g).mp e,?_⟩
        simp [view,t,e] at i j
        exact i.trans j.symm
  rintro ⟨r,z,w,k,l,hz,all⟩ _ _
  refine ⟨z,⟨r,k,l⟩,?_⟩
  rintro u _ t ⟨fit,eq⟩
  subst t
  obtain ⟨y,v,g,hy,e⟩ := all u fit
  refine ⟨y,g,observe w,?_,?_⟩
  · simp [view,(launch_exact _ _ _ _ l).mpr hz]
  simp [view,(launch_exact _ _ _ _ g).mpr hy,e]
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
