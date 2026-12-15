import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateReviewOrder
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
variable (c : Clock) (u : Report P)

def reconciled (a : Allocation P) (w : Account P) :=
  due w.debts + volume w.sent = due a.claims ∧
  ∀ k, claimsFor k w.debts + paidFor k w.sent = claimsFor k a.claims

def start (a : Allocation P) : Account P := ⟨a.claims,[],none⟩

theorem initial (a : Allocation P) : reconciled a (start a) := ⟨rfl,fun _ => rfl⟩

theorem advance (a : Allocation P) (w z : Account P) (i : Item P)
    (s : reconciled a w) (h : step c u w i = some z) : reconciled a z := by
  obtain ⟨_,d,t,_⟩ := step_exact _ _ _ _ _ h
  have g := (deducted _ _ _ d).1
  obtain ⟨m,l⟩ := s
  constructor
  · simp only [volume,t,BatchPayments.sum] at m ⊢
    omega
  intro k
  have b := perClaim _ _ _ d k
  have j := l k
  simp only [paidFor,t,BatchPayments.sum] at j ⊢
  omega

theorem closed (a : Allocation P) (w z : Account P) (xs : List (Item P))
    (ok : reconciled a w) (h : run c u w xs = .ok z) :
    reconciled a z ∧ volume z.sent = volume w.sent + BatchPayments.sum (fun i => i.2.units) xs := by
  induction xs generalizing w with
  | nil => cases h; exact ⟨ok,rfl⟩
  | cons i xs ih =>
    cases t : step c u w i with
    | none => simp [run,t] at h
    | some y =>
      simp only [run,t] at h
      obtain ⟨m,e⟩ := ih y (advance _ _ _ _ _ _ ok t) h
      have q := (step_exact _ _ _ _ _ t).2.2.1
      refine ⟨m,?_⟩
      simp only [volume,q,BatchPayments.sum] at e ⊢
      omega

theorem cut (w z : Account P) (xs ys : List (Item P))
    (h : run c u w (xs ++ ys) = .ok z) :
    ∃ y, run c u w xs = .ok y ∧ run c u y ys = .ok z := by
  induction xs generalizing w with
  | nil => exact ⟨w,rfl,h⟩
  | cons i xs ih =>
    cases t : step c u w i with
    | none => simp [run,t] at h
    | some y =>
      simp only [List.cons_append,run,t] at h
      obtain ⟨l,m,g⟩ := ih _ h
      exact ⟨l,by simp [run,t,m],g⟩

def prefixSafe (a : Allocation P) (z : Account P) (xs : List (Item P)) :=
  ∀ l r, xs = l ++ r → ∃ y, run c u (start a) l = .ok y ∧ run c u y r = .ok z ∧
    reconciled a y ∧ volume y.sent = BatchPayments.sum (fun i => i.2.units) l ∧
    ∀ q, run c u (start a) l = .ok q → q = y

theorem every (a : Allocation P) (z : Account P) (xs : List (Item P))
    (h : run c u (start a) xs = .ok z) : prefixSafe c u a z xs := by
  intro l r e
  subst xs
  obtain ⟨y,t,g⟩ := cut _ _ _ _ _ _ h
  obtain ⟨k,v⟩ := closed _ _ _ _ _ _ (initial a) t
  exact ⟨y,t,g,k,by simpa [start,volume,BatchPayments.sum] using v,
    fun _ e => Except.ok.inj (e.symm.trans t)⟩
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
