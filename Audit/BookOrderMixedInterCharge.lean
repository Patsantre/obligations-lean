import Audit.BookOrderMixedInterCompile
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

theorem uniqueAccount {b : Ledger P} {ns : Notices P} {t : Moment} {ps : Lines P}
    {stop : Option (Ticket P)} {r : Relation} (hr : chronological r) {x y : Setoff.Result P}
    (a : account b ns t ps stop r x) (c : account b ns t ps stop r y) : x = y := by
  obtain ⟨ys,⟨xs,h,o,g⟩,run⟩ := a
  obtain ⟨zs,⟨ws,k,d,l⟩,other⟩ := c
  rw [h] at k
  cases k
  rw [oneOrder hr o d (Bool.and_eq_true _ _ |>.mp g).1 (Bool.and_eq_true _ _ |>.mp l).1] at run
  exact Except.ok.inj (run.symm.trans other)

open BatchPayments (step post)
open BatchSettlement (opening)
open BatchTimeline (matchesPayment)
variable (ns : Notices P) (b : Ledger P) (ps : Lines P) (p : Ticket P)
local notation "t" => p.payment.stamp
local notation "pay" => p.payment.payment

def executed (r : Relation) (x : Answer) :=
  ∃ l, account b ns t ps (some p) r l ∧ step t t (opening t t l) pay x ∧
    ∃ next, account b ns t (ps ++ [(p,x)]) (some p) r next ∧ matchesPayment p.payment x next

def debit (k : Answer → Constraint) : Constraint :=
  readAtCut b ns t ps (some p) fun l =>
    match post t (opening t t l) pay with
    | none => constant false
    | some x => readAtCut b ns t (ps ++ [(p,x)]) (some p) fun next =>
      if matchesPayment p.payment x next then k x else constant false

theorem debit_exact {r : Relation} (hr : chronological r) (k : Answer → Constraint) :
    (debit ns b ps p k).run r = true ↔ ∃ x, executed ns b ps p r x ∧ (k x).run r = true := by
  have clock : (t).before t = false := by simp [Moment.before]
  rw [debit,read_exact _ _ _ hr]
  constructor
  · rintro ⟨l,m,h⟩
    cases e : post t (opening t t l) pay with
    | none => simp [e,constant] at h
    | some x =>
      simp only [e,read_exact _ _ _ hr] at h
      obtain ⟨next,n,q⟩ := h
      split at q
      · rename_i yes
        exact ⟨x,⟨l,m,(BatchPayments.post_exact _ _ _ _ clock _).mp e,next,n,yes⟩,q⟩
      contradiction
  rintro ⟨x,⟨l,m,s,next,n,h⟩,q⟩
  refine ⟨l,m,?_⟩
  simp only [(BatchPayments.post_exact _ _ _ _ clock _).mpr s,read_exact _ _ _ hr]
  exact ⟨next,n,by simpa only [if_pos h] using q⟩

theorem debit_unique {r : Relation} (hr : chronological r) {x y : Answer}
    (m : executed ns b ps p r x) (n : executed ns b ps p r y) : x = y := by
  obtain ⟨l,h,s,_⟩ := m
  obtain ⟨z,k,d,_⟩ := n
  cases uniqueAccount hr h k
  have clock : (t).before t = false := by simp [Moment.before]
  exact Option.some.inj (((BatchPayments.post_exact _ _ _ _ clock _).mpr s).symm.trans
    ((BatchPayments.post_exact _ _ _ _ clock _).mpr d))


end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
