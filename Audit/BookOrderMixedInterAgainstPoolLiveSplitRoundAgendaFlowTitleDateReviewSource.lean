import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateReviewPrefix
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
namespace Title
namespace Dated
namespace Review
theorem source (ds : List (Due P)) (k : Key P) (h : 0 < claimsFor k ds) :
    ∃ d ∈ ds, obligationKey d = k ∧ 0 < d.units := by
  induction ds with
  | nil => contradiction
  | cons d ds ih =>
    change 0 < (if obligationKey d = k then d.units else 0) + claimsFor k ds at h
    by_cases v : 0 < claimsFor k ds
    · obtain ⟨e,g,q⟩ := ih v
      exact ⟨e,.tail _ g,q⟩
    split at h
    · rename_i eq
      exact ⟨d,.head _,eq,by omega⟩
    omega

def backed (b : Basis) (u : Report P) (c : Clock) (i : Item P) :=
  ∃ p ∈ u.journal.posted, (c (originTag p)).before (c (tag i)) = true ∧
    ((paymentKey i.2 = obligationKey (passThrough p) ∧ p.credited = true ∧ 0 < onward p) ∨
     (∃ n, paymentKey i.2 = obligationKey (restitution p n) ∧
       p.credited = false ∧ b p.request.id = some n ∧ 0 < n ∧ n ≤ mistaken p))

variable (c : Clock) (u : Report P) (b : Basis) (a : Allocation P)
theorem funded (w z : Account P) (i : Item P)
    (base : allocate b u.journal.posted = .ok a) (ok : reconciled a w)
    (t : step c u w i = some z) :
    backed b u c i ∧ 0 < i.2.units ∧
    paidFor (paymentKey i.2) w.sent + i.2.units ≤ claimsFor (paymentKey i.2) a.claims := by
  obtain ⟨f,d,_,_⟩ := step_exact _ _ _ _ _ t
  simp only [fresh,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at f
  have pos : 0 < i.2.units := f.1.1.1.1.1.2
  have e := perClaim _ _ _ d (paymentKey i.2)
  simp only [↓reduceIte] at e
  have j := ok.2 (paymentKey i.2)
  refine ⟨?_,pos,by omega⟩
  obtain ⟨x,g,k,n⟩ := source a.claims (paymentKey i.2) (by omega)
  obtain ⟨p,m,y,q,v⟩ := (allocated _ _ _ base).2 x g
  have time := f.2 p m
  have same : p.request.id = i.2.source := by
    rcases v with rfl|rfl <;> exact congrArg Prod.fst k
  refine ⟨p,m,by simpa [same] using time,?_⟩
  rcases v with rfl|rfl
  · have l := onward_le p
    have r : 0 < onward p := n
    refine .inl ⟨k.symm,?_,r⟩
    cases t : p.credited <;> simp [paid,t] at l ⊢
    omega
  have h : 0 < y := n
  obtain ⟨_,cap,proved⟩ := single _ _ _ q
  exact .inr ⟨y,k.symm,(proved h).2.2,(proved h).1,h,cap⟩
end Review
end Dated
end Title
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
