import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaRecovery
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
variable (f : File P) (mode : AssignedSetoff.Reading)
  (v : Evidence) (xs : List (Transfer P))
def outcome (r : Relation) (w : Journal P) (a : Account P) :=
  resolves f mode r w ∧ recover f v xs w = some a ∧
  ∃ z l, Live.resolves f.docket mode r z ∧
    z.lines.find? (fun l => passive l.plan == f.target) = some l ∧
    conserved xs w l.plan.a.history.price.chain.base.claim.quantity a ∧
    ∃ s, atClose (closing f.docket) z l.plan.a = some s ∧
      outstanding a.ledger + newCash xs + mergers w + credits w + offsets w +
        Live.sum (passive l.plan) z + marked .cash s.stock + marked .identity s.stock =
        l.plan.a.history.price.chain.base.claim.quantity

theorem integrated (r : Relation) (w : Journal P) (a : Account P) :
    outcome f mode v xs r w a ↔ resolves f mode r w ∧ recover f v xs w = some a := by
  constructor
  · intro h; exact ⟨h.1,h.2.1⟩
  rintro ⟨g,h⟩
  refine ⟨g,h,?_⟩
  obtain ⟨_,_,z,p,replay',_,_,l,line,sound',s,t,eq⟩ := g
  obtain ⟨_,_,_,_,_,_,_,_,safe'⟩ := replay'
  have k := recovery f v xs w a sound' safe'.2.2 h
  refine ⟨z,l,p,line,k,s,t,?_⟩
  rw [k.2.2.2.2]
  exact eq

variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "F" => fits ds policy vs edge rules
variable {V : Type} (observe : Account P → V)
def answer (w : Journal P) := (recover f v xs w).map observe

theorem returns105 [DecidableEq V] (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) :
    robust f mode (answer f v xs observe) a.journal rows vs edge rules ids js = some true ↔
      ∃ r w d, F r ∧ outcome f mode v xs r w d ∧
        ∀ u, F u → ∃ z y, outcome f mode v xs u z y ∧ observe d = observe y := by
  rw [robust105 f mode ds policy vs edge rules _ h ids js ci cj]
  simp only [integrated]
  constructor
  · intro joint
    obtain ⟨w,⟨r,k,l⟩,all⟩ := joint ⟨(),⟨0,0⟩,⟨0,0⟩,()⟩ trivial
    obtain ⟨_,_,_,val,_⟩ := all r () r ⟨k,rfl⟩
    cases t : recover f v xs w with
    | none => simp [answer,t] at val
    | some d =>
      refine ⟨r,w,d,k,⟨l,t⟩,?_⟩
      intro u fit
      obtain ⟨z,g,o,i,j⟩ := all u () u ⟨fit,rfl⟩
      cases e : recover f v xs z with
      | none => simp [answer,e] at j
      | some y =>
        refine ⟨z,y,⟨g,e⟩,?_⟩
        simp [answer,t,e] at i j
        exact i.trans j.symm
  rintro ⟨r,w,d,k,⟨l,t⟩,all⟩ _ _
  refine ⟨w,⟨r,k,l⟩,?_⟩
  rintro u _ z ⟨fit,eq⟩
  subst z
  obtain ⟨y,c,⟨g,hy⟩,e⟩ := all u fit
  exact ⟨y,g,observe d,by simp [answer,t],by simp [answer,hy,e]⟩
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
