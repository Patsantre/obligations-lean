import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaAll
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
inductive Kind where
  | turnover | redirected | refund | excess
  deriving DecidableEq

structure Finding where
  turnover : ClaimTransfer.CollectionRule := .all
  redirected : Nat := 0
  refund : Nat := 0
  excess : Nat := 0

structure Due (P : Type) where
  source : String
  kind : Kind
  debtor : P
  creditor : P
  units : Nat

def obligation (d : Due P) := Money.paymentDuty d.debtor d.creditor id d.units

theorem obligation_exact (d : Due P) :
    obligation d = none ↔ d.units = 0 := by
  by_cases h : d.units = 0 <;> simp [obligation,Money.paymentDuty,h]

structure Allocation (P : Type) where
  claims : List (Due P) := []
  retained : Nat := 0

def due (ds : List (Due P)) := BatchPayments.sum Due.units ds
def face (a : Allocation P) := due a.claims + a.retained

def forwarded (r : Receipt P) (v : Finding) := if r.holder = r.recipient then 0 else
  (ClaimTransfer.AtOld.mk r.credited r.misdirected 0 0 r.misdirected).owed v.turnover 0

def assign (payer : P) (r : Receipt P) (v : Finding) : Option (Allocation P) :=
  let sent := forwarded r v
  let row := fun k toParty n => Due.mk r.id k r.recipient toParty n
  let ds := [row .turnover r.holder sent,row .redirected r.holder v.redirected,
    row .refund payer v.refund,row .excess payer v.excess]
  if sent ≤ r.credited ∧ v.redirected + v.refund ≤ r.misdirected ∧ v.excess ≤ r.excess ∧
      (0 < v.redirected → r.holder ≠ r.recipient) ∧ r.recipient ≠ payer then
    some ⟨ds,r.tender - due ds⟩
  else none

theorem assign_exact (payer : P) (r : Receipt P) (v : Finding) (a : Allocation P)
    (ok : Round.balanced r) (h : assign payer r v = some a) :
    face a = r.tender ∧ v.redirected + v.refund ≤ r.misdirected ∧ v.excess ≤ r.excess := by
  unfold assign at h
  dsimp only at h
  split at h
  · rename_i checks
    cases Option.some.inj h
    unfold Round.balanced at ok
    refine ⟨?_,checks.2.1,checks.2.2.1⟩
    simp only [face,due,BatchPayments.sum]
    omega
  contradiction

def join (x y : Allocation P) : Allocation P := ⟨x.claims ++ y.claims,x.retained+y.retained⟩

theorem due_append (x y : List (Due P)) : due (x ++ y) = due x + due y := by
  unfold due
  induction x with
  | nil => simp [BatchPayments.sum]
  | cons d ds ih => simp [BatchPayments.sum,ih,Nat.add_assoc]

abbrev Evidence := String → Option Finding
def resolve (payer : P) (v : Evidence) (r : Receipt P) : Option (Allocation P) :=
  if r.holder = r.recipient ∧ r.misdirected = 0 ∧ r.excess = 0 then
    some ⟨[],r.tender⟩
  else (v r.id).bind (assign payer r)

def allocate (payer : P) (v : Evidence) : List (Receipt P) → Option (Allocation P)
  | [] => some {}
  | r :: rs => do
    let x ← resolve payer v r
    let y ← allocate payer v rs
    return join x y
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
