import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaRemit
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
def run : Ledger P → List (Transfer P) → Option (Ledger P)
  | w,[] => some w
  | w,x :: xs => (remit w x).bind fun y => run y xs

def volume (xs : List (Transfer P)) := BatchPayments.sum Transfer.units xs
def newCash (xs : List (Transfer P)) :=
  BatchPayments.sum (fun x => if x.kind = .redirected then x.units else 0) xs

theorem completed {n : Nat} (w z : Ledger P) (xs : List (Transfer P))
    (v : sound n w.sheet) (h : run w xs = some z) :
    sound n z.sheet ∧ due z.claims + volume xs = due w.claims ∧
    z.paid = w.paid + volume xs ∧ z.fresh = w.fresh + newCash xs ∧
    outstanding z + newCash xs = outstanding w := by
  induction xs generalizing w with
  | nil =>
    cases Option.some.inj h
    exact ⟨v,rfl,rfl,rfl,rfl⟩
  | cons x xs ih =>
    cases e : remit w x with
    | none => simp [run,e] at h
    | some y =>
      rw [run,e] at h
      obtain ⟨s,_,_,_,_,sub,paid,fresh,eq,_⟩ := remitted _ _ _ v e
      obtain ⟨t,a,b,c,d⟩ := ih y s h
      simp only [volume,newCash,BatchPayments.sum] at a b c d ⊢
      exact ⟨t,by omega,by omega,by omega,by omega⟩

structure Account (P : Type) where
  ledger : Ledger P
  retained : Nat

def start (w : Journal P) (a : Allocation P) : Ledger P :=
  ⟨w.page.record.sheet,a.claims,w.page.record.through,w.page.record.seen,0,0⟩

variable (f : File P) (v : Evidence) (xs : List (Transfer P)) (w : Journal P)
def recover : Option (Account P) := do
  let a ← allocate f.target.debtor v w.receipts
  let z ← run (start w a) xs
  return ⟨z,a.retained⟩

def conserved (n : Nat) (a : Account P) :=
  sound n a.ledger.sheet ∧
  due a.ledger.claims + volume xs + a.retained = BatchPayments.sum Receipt.tender w.receipts ∧
  a.ledger.paid = volume xs ∧ a.ledger.fresh = newCash xs ∧
  outstanding a.ledger + newCash xs = openAmount w

theorem recovery {n : Nat} (a : Account P) (s : sound n w.page.record.sheet)
    (ok : ∀ r ∈ w.receipts, Round.balanced r) (h : recover f v xs w = some a) :
    conserved xs w n a := by
  cases e : allocate f.target.debtor v w.receipts with
  | none => simp [recover,e] at h
  | some d =>
    cases g : run (start w d) xs with
    | none => simp [recover,e,g] at h
    | some z =>
      simp [recover,e,g] at h
      subst a
      obtain ⟨t,k,p,q,o⟩ := completed (start w d) z xs s g
      exact ⟨t,(congrArg (· + d.retained) k).trans (allocated _ _ _ _ ok e),
        p.trans (Nat.zero_add _),q.trans (Nat.zero_add _),o⟩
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
