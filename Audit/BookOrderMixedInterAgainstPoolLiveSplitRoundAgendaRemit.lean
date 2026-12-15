import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaAssign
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
structure Ledger (P : Type) where
  sheet : Sheet P
  claims : List (Due P)
  through : Moment
  seen : List String
  paid : Nat := 0
  fresh : Nat := 0

def close (w : Ledger P) (x : Transfer P) (ds : List (Due P)) (y : Sheet P) (fresh : Nat) :
    Ledger P := ⟨y,ds,x.time,x.id :: w.seen,w.paid+x.units,w.fresh+fresh⟩

def remit (w : Ledger P) (x : Transfer P) : Option (Ledger P) := do
  if w.through.before x.time = true ∧ x.id ∉ w.seen ∧ 0 < x.units then
    let ds ← deduct x w.claims
    if x.kind = .redirected then
      if x.units ≤ amount x.recipient w.sheet then
        some (close w x ds (move w.sheet x.recipient x.units (.extinguish .cash x.time x.id)) x.units)
      else none
    else some (close w x ds w.sheet 0)
  else none

def outstanding (w : Ledger P) := size (flatten w.sheet.lots)
def proper (w : Ledger P) (x : Transfer P) (y : Ledger P) :=
  w.through.before x.time = true ∧ x.id ∉ w.seen ∧ 0 < x.units ∧
  (∃ d ∈ w.claims, matchesDue x d ∧ x.units ≤ d.units) ∧
  due y.claims + x.units = due w.claims ∧ y.paid = w.paid+x.units ∧
  y.fresh = w.fresh + (if x.kind = .redirected then x.units else 0) ∧
  outstanding y + y.fresh = outstanding w + w.fresh ∧
  (x.kind ≠ .redirected → y.sheet = w.sheet)

theorem remitted {n : Nat} (w : Ledger P) (x : Transfer P) (y : Ledger P)
    (s : sound n w.sheet) (h : remit w x = some y) : sound n y.sheet ∧ proper w x y := by
  unfold remit at h
  split at h
  · rename_i ok
    cases e : deduct x w.claims with
    | none => simp [e] at h
    | some ds =>
      obtain ⟨sub,existsDue⟩ := deducted _ _ _ e
      simp only [e,bind,Option.bind] at h
      split at h
      · rename_i k
        split at h
        · rename_i cap
          cases Option.some.inj h
          let c : Change P := ⟨x.recipient,x.units,.extinguish .cash x.time x.id⟩
          have loss := moved w.sheet c cap
          exact ⟨preserves w.sheet c.source c.units c.target s,ok.1,ok.2.1,ok.2.2,existsDue,sub,rfl,
            by rw [if_pos k]; rfl,by
              change size (flatten (effect w.sheet c).lots) + (w.fresh + x.units) = _
              change size (flatten (effect w.sheet c).lots) + x.units = _ at loss
              unfold outstanding
              omega,fun ne => False.elim (ne k)⟩
        contradiction
      rename_i k
      cases Option.some.inj h
      exact ⟨s,ok.1,ok.2.1,ok.2.2,existsDue,sub,rfl,by rw [if_neg k]; rfl,rfl,fun _ => rfl⟩
  contradiction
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
