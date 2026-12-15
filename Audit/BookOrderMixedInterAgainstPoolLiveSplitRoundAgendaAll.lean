import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaModel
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
variable (f : File P) (mode : AssignedSetoff.Reading)
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "F" => fits ds policy vs edge rules
variable {C V : Type} (view : Journal P → C → Option V)
local notation "R" => resolves f mode
local notation "M" => model f mode ds policy vs edge rules
def settled :=
  ∃ r x, F r ∧ R r x ∧ ∀ u, F u → ∃ y, R u y ∧
    ∀ c, agrees (fun z => view z c) x y

theorem singletons : settled f mode ds policy vs edge rules view ↔
    JointlyRealizable (M (fun _ => some ())) ∧
      ∀ c, JointlyRealizable (M (fun x => view x c)) := by
  constructor
  · rintro ⟨r,x,fit,p,all⟩
    constructor
    · intro _ _
      refine ⟨x,⟨r,fit,p⟩,?_⟩
      rintro u _ t ⟨k,e⟩
      subst t
      obtain ⟨y,l,_⟩ := all u k
      exact ⟨y,l,(),rfl,rfl⟩
    intro c _ _
    refine ⟨x,⟨r,fit,p⟩,?_⟩
    rintro u _ t ⟨k,e⟩
    subst t
    obtain ⟨y,l,each⟩ := all u k
    exact ⟨y,l,each c⟩
  rintro ⟨zero,each⟩
  obtain ⟨x,⟨r,m,p⟩,all⟩ := zero ⟨(),⟨0,0⟩,⟨0,0⟩,()⟩ trivial
  refine ⟨r,x,m,p,?_⟩
  intro u fit
  obtain ⟨y,h,_⟩ := all u () u ⟨fit,rfl⟩
  refine ⟨y,h,?_⟩
  intro c
  obtain ⟨w,_,sat⟩ := each c ⟨(),⟨0,0⟩,⟨0,0⟩,()⟩ trivial
  obtain ⟨x',q,v,i,j⟩ := sat r () r ⟨m,rfl⟩
  obtain ⟨y',g,b,t,l⟩ := sat u () u ⟨fit,rfl⟩
  cases unique _ _ m.2.1 p q
  cases unique _ _ fit.2.1 h g
  cases Option.some.inj (i.symm.trans t)
  exact ⟨v,j,l⟩

theorem all105 [DecidableEq V] (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) :
    settled f mode ds policy vs edge rules view ↔
      robust f mode (fun _ => some ()) a.journal rows vs edge rules ids js = some true ∧
      ∀ c, robust f mode (fun x => view x c) a.journal rows vs edge rules ids js = some true := by
  simp only [singletons,robust105 _ _ _ _ _ _ _ _ h ids js ci cj]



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
