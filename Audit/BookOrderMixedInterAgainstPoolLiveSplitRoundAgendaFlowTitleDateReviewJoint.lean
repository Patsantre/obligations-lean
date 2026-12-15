import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateReviewResolve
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
variable (f : CaseFile P) (mode : AssignedSetoff.Reading) (b : Basis) (xs : List (Item P))

def supported (r : Relation) (z : Result P) :=
  let c := stamp (keys f xs) r
  let u := z.book
  let a := z.opening
  let y := z.account
  balanced f mode r u ∧ prefixSafe c u a y (sort c xs) ∧ reconciled a y ∧
  volume y.sent = BatchPayments.sum (fun i => i.2.units) xs ∧
  due y.debts + volume y.sent + a.retained = BatchPayments.sum tender u.journal.posted ∧
  ∀ l i t, sort c xs = l ++ i :: t →
    ∃ w, run c u (start a) l = .ok w ∧ backed b u c i ∧
      (∀ p ∈ u.journal.posted, p.request.id = i.2.source → r (originTag p,tag i) = true) ∧
      0 < i.2.units ∧ paidFor (paymentKey i.2) w.sent + i.2.units ≤ claimsFor (paymentKey i.2) a.claims

theorem certificate {r : Relation} (hr : chronological r) (z : Result P)
    (h : resolved f mode b xs r z) : supported f mode b xs r z := by
  let c := stamp (keys f xs) r
  obtain ⟨q,g,a,t⟩ := h
  have cuts := every _ _ _ _ _ t
  obtain ⟨ok,eq⟩ := closed _ _ _ _ _ _ (initial _) t
  have e := (allocated _ _ _ a).1
  refine ⟨Dated.certificate _ _ hr _ q,cuts,ok,?_,?_,?_⟩
  · rw [eq,weight]
    simp [volume,start,BatchPayments.sum]
  · rw [ok.1]; exact e
  intro l i tail order
  obtain ⟨w,j,k,m,_⟩ := cuts l (i :: tail) order
  cases s : step c z.book w i with
  | none => simp only [run,s] at k
  | some y =>
    obtain ⟨p,n,cap⟩ := funded _ _ _ _ _ _ _ a m s
    refine ⟨w,j,p,?_,n,cap⟩
    intro x v id
    have prior := ((Bool.and_eq_true ..).mp (step_exact _ _ _ _ _ s).1).2
    have time := List.all_eq_true.mp prior x v
    have lt : (c (originTag x)).before (c (tag i)) = true := by simpa [id] using time
    have kx : originTag x ∈ keys f xs := List.mem_append_of_mem_left _
      (of_decide_eq_true (List.all_eq_true.mp ((Bool.and_eq_true ..).mp g).2 x v))
    have mi : i ∈ sort c xs := by rw [order]; exact List.mem_append_of_mem_right _ (.head _)
    have ki : tag i ∈ keys f xs := List.mem_append_of_mem_right _
      (List.mem_map_of_mem tag ((member ..).mp mi))
    exact (reflects hr _ _ _ kx ki).symm.trans lt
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
