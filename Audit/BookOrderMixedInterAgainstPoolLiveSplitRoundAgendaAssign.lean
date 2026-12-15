import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFunds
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
variable (payer : P) (v : Evidence)
theorem resolved (r : Receipt P) (a : Allocation P) (ok : Round.balanced r)
    (h : resolve payer v r = some a) : face a = r.tender := by
  unfold resolve at h
  split at h
  · cases Option.some.inj h
    simp [face,due,BatchPayments.sum]
  cases e : v r.id with
  | none => simp [e] at h
  | some g =>
    rw [e] at h
    exact (assign_exact payer r g a ok h).1

theorem allocated (rs : List (Receipt P)) (a : Allocation P)
    (ok : ∀ r ∈ rs, Round.balanced r) (h : allocate payer v rs = some a) :
    face a = BatchPayments.sum Receipt.tender rs := by
  induction rs generalizing a with
  | nil => cases Option.some.inj h; rfl
  | cons r rs ih =>
    rw [List.forall_mem_cons] at ok
    cases e : resolve payer v r with
    | none => simp [allocate,e] at h
    | some x =>
      cases t : allocate payer v rs with
      | none => simp [allocate,e,t] at h
      | some y =>
        simp [allocate,e,t] at h
        subst a
        have l := resolved payer v r x ok.1 e
        have k := ih y ok.2 t
        simp only [face,join,due_append,BatchPayments.sum] at l k ⊢
        omega

structure Transfer (P : Type) where
  id : String
  time : Moment
  source : String
  kind : Kind
  sender : P
  recipient : P
  units : Nat

def matchesDue (x : Transfer P) (d : Due P) :=
  x.source = d.source ∧ x.kind = d.kind ∧ x.sender = d.debtor ∧ x.recipient = d.creditor

instance (x : Transfer P) (d : Due P) : Decidable (matchesDue x d) := by
  unfold matchesDue
  infer_instance

def deduct (x : Transfer P) : List (Due P) → Option (List (Due P))
  | [] => none
  | d :: ds => if matchesDue x d then
      if x.units ≤ d.units then some ({d with units := d.units-x.units} :: ds) else none
    else (deduct x ds).map (d :: ·)

theorem deducted (x : Transfer P) (ds ys : List (Due P)) (h : deduct x ds = some ys) :
    due ys + x.units = due ds ∧ ∃ d ∈ ds, matchesDue x d ∧ x.units ≤ d.units := by
  induction ds generalizing ys with
  | nil => contradiction
  | cons d ds ih =>
    rw [deduct] at h
    split at h
    · rename_i ok
      split at h
      · rename_i cap
        cases Option.some.inj h
        refine ⟨?_,d,.head _,ok,cap⟩
        simp [due,BatchPayments.sum]; omega
      contradiction
    cases e : deduct x ds with
    | none => simp [e] at h
    | some z =>
      simp [e] at h
      subst ys
      obtain ⟨k,y,m,t,u⟩ := ih z e
      refine ⟨?_,y,.tail _ m,t,u⟩
      simp only [due,BatchPayments.sum] at k ⊢
      omega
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
