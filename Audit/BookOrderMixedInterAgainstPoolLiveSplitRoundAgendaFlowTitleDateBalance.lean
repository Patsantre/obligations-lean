import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateSettle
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
theorem onward_le (p : Posting P) : onward p ≤ paid p := by
  unfold onward
  split
  · omega
  simp only [ClaimTransfer.AtOld.owed,ClaimTransfer.AtOld.forwarded,Nat.add_zero,Nat.sub_zero]
  cases p.order.collection with
  | fraction n d pos le =>
    simp only [ClaimTransfer.CollectionRule.share]
    have g := (Nat.le_div_iff_mul_le pos).mpr
      (Nat.le_trans (Nat.div_mul_le_self (paid p * n) d) (Nat.mul_le_mul_left (paid p) le))
    rwa [Nat.mul_div_cancel _ pos] at g
  | _ => simp [ClaimTransfer.CollectionRule.share] <;> omega

theorem totals (w : Journal P) (k : Key P) :
    postedAt w k tender = postedAt w k paid + postedAt w k mistaken ∧
    postedAt w k onward ≤ postedAt w k paid := by
  unfold postedAt
  induction w.posted with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons p ps ih =>
    have l := onward_le p
    have e : tender p = paid p + mistaken p := by cases h : p.credited <;> simp [paid,mistaken,h]
    simp only [BatchPayments.sum]
    split <;> constructor <;> omega

def balanced (f : CaseFile P) (mode : AssignedSetoff.Reading) (r : Relation) (u : Report P) :=
  let w := u.journal
  let z := u.register
  soundRun (filtered f w) mode w.plan.reverse r z ∧
  ∀ p ∈ w.posted,
    let k := paymentKey p.request
    correct f (stamp (keys f) r) p ∧
    z.core.book.page.record.seen.contains p.request.id = p.credited ∧
    amountAt w k = total (z.rights k) ∧
    amountAt w k + postedAt w k tender = originAmount k (original k) z + postedAt w k mistaken ∧
    postedAt w k onward ≤ postedAt w k paid

theorem certificate (f : CaseFile P) (mode : AssignedSetoff.Reading) {r : Relation}
    (hr : chronological r) (u : Report P) (h : accepted f mode r u) :
    balanced f mode r u := by
  obtain ⟨_,_,t,_,g,all⟩ := h
  have q := certifies _ _ _ hr _ g
  have ok := all_safe _ _ _ _ _ (by simp [safe]) t
  refine ⟨q,?_⟩
  obtain ⟨_,_,_,_,_,_,_,xs,_,cuts⟩ := q
  obtain ⟨y,_,fin,_,_,m,_⟩ := cuts xs [] (List.append_nil _).symm
  have eq : y = u.register := Option.some.inj fin
  subst y
  intro p e
  have l := all p e
  simp only [matchesBook,Bool.and_eq_true,beq_iff_eq] at l
  obtain ⟨⟨a,b⟩,d⟩ := l
  have j := totals u.journal (paymentKey p.request)
  refine ⟨ok p e,d,a.trans (m.1.1 _).symm,?_,j.2⟩
  simp only [originAmount,↓reduceIte,a,j.1,b,Nat.add_assoc]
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
