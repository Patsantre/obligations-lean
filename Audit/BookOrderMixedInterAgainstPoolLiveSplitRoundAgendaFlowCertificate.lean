import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowModel
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowPrefix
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
def certified (f : File P) (mode : AssignedSetoff.Reading) (r : Relation) (z : State P) :=
  let schedule := script (stamp (keys f) r) f
  ∃ u, Live.resolves f.docket mode r u ∧
    ∃ l, u.lines.find? (fun l => passive l.plan == schedule.target) = some l ∧
    ∃ s, atClose (closing f.docket) u l.plan.a = some s ∧
    let b : Base P := ⟨l.plan.a,s⟩
    let start := initialState (closing f.docket) u l.plan.a s
    (∀ xs ys, schedule.actions = xs ++ ys →
      ∃ y, run b f.evidence schedule.letters start xs = some y ∧
        run b f.evidence schedule.letters y ys = some z ∧
        safe b f.evidence (baseBook f.docket.batch).records y ∧ payments y ∧
        principal y = principal start ∧
        ∀ y', run b f.evidence schedule.letters start xs = some y' → y' = y) ∧
    ∀ xs ys x, schedule.actions = xs ++ .send x :: ys →
      ∃ y a, run b f.evidence schedule.letters start xs = some y ∧
        allocate b.origin.history.price.chain.base.claim.debtor f.evidence y.book.receipts = some a ∧
        0 < x.units ∧ paidFor (paymentKey x) y.sent + x.units ≤ claimsFor (paymentKey x) a.claims

theorem certificate (f : File P) (mode : AssignedSetoff.Reading) {r : Relation} (hr : chronological r)
    (z : State P) (h : solve f mode r = some z) : certified f mode r z := by
  obtain ⟨_,_,u,g,l,found,_,_,_,s,hs,tr,_⟩ := (exactSolve f mode hr z).mp h
  have good := replay_valid _ _ _ _ ((evaluate_exact ..).mp hs)
  have init := start_safe f.docket f.evidence u g l.plan.a s good
  refine ⟨u,g,l,found,s,hs,?_,?_⟩
  · intro xs ys eq
    rw [eq] at tr
    exact atPrefix _ _ _ xs ys tr init
  intro xs ys x eq
  rw [eq] at tr
  exact funded _ _ _ xs ys x tr init

variable {a : Archive P} {rows : List (Notice String)}
variable (f : File P) (mode : AssignedSetoff.Reading)
  (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
  {V : Type} [DecidableEq V] (view : State P → Option V)
local notation "F" => fits ds policy vs edge rules

theorem certified105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) :
    robust f mode view a.journal rows vs edge rules ids js = some true ↔
      (∃ r, F r) ∧ ∃ v, ∀ r, F r → ∃ w, solve f mode r = some w ∧
        view w = some v ∧ certified f mode r w ∧
        ∀ y, resolves f mode r y → y = w := by
  rw [robust105 f mode ds policy vs edge rules view h ids js ci cj]
  constructor
  · intro joint
    obtain ⟨x,⟨t,k,_⟩,all⟩ := joint ⟨(),⟨0,0⟩,⟨0,0⟩,()⟩ trivial
    obtain ⟨_,_,v,hx,_⟩ := all t () t ⟨k,rfl⟩
    refine ⟨⟨t,k⟩,v,?_⟩
    intro r fit
    obtain ⟨w,p,u,e,g⟩ := all r () r ⟨fit,rfl⟩
    have hr := fit.2.1
    have s := (exactSolve f mode hr w).mpr p
    have uv := Option.some.inj (e.symm.trans hx)
    subst u
    refine ⟨w,s,g,certificate f mode hr w s,?_⟩
    intro y hy
    exact Option.some.inj (((exactSolve f mode hr y).mpr hy).symm.trans s)
  rintro ⟨⟨t,k⟩,v,all⟩ _ _
  obtain ⟨x,s,e,_⟩ := all t k
  refine ⟨x,⟨t,k,(exactSolve f mode k.2.1 x).mp s⟩,?_⟩
  rintro r _ u ⟨fit,rfl⟩
  obtain ⟨y,p,g,_⟩ := all u fit
  exact ⟨y,(exactSolve f mode fit.2.1 y).mp p,v,e,g⟩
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
