import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowCertificate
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
abbrev Lots (P : Type) := List (P × Nat)

def balance (p : P) (xs : Lots P) :=
  BatchPayments.sum (fun x => if x.1 = p then x.2 else 0) xs

def total (xs : Lots P) := BatchPayments.sum Prod.snd xs

def clear (p : P) (xs : Lots P) := xs.filter (fun x => decide (x.1 ≠ p))

theorem cleared (p : P) (xs : Lots P) :
    total (clear p xs) + balance p xs = total xs ∧
    ∀ q, balance q (clear p xs) = if q = p then 0 else balance q xs := by
  induction xs with
  | nil => simp [clear,total,balance,BatchPayments.sum]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih
    by_cases h : x.1 = p
    · simp only [clear,List.filter,h,ne_eq,not_true_eq_false,show decide False = false from rfl,Bool.false_eq_true,
        ↓reduceIte,total,balance,BatchPayments.sum] at a b ⊢
      refine ⟨by omega,fun q => ?_⟩
      rw [b]
      by_cases e : q = p
      · simp [e]
      simp [e,Ne.symm e]
    simp only [clear,List.filter,decide_eq_true h,↓reduceIte,total,balance,BatchPayments.sum] at a b ⊢
    refine ⟨?_,fun q => ?_⟩
    · simp only [if_neg h]; omega
    rw [b]
    by_cases e : q = p <;> simp [e,h]

theorem bounded (p : P) (xs : Lots P) : balance p xs ≤ total xs := by
  have := (cleared p xs).1
  omega

def put (p : P) (n : Nat) (xs : Lots P) : Lots P := (p,n) :: clear p xs

theorem put_total (p : P) (n : Nat) (xs : Lots P) :
    total (put p n xs) + balance p xs = total xs + n := by
  change n + total (clear p xs) + _ = _
  rw [Nat.add_assoc,(cleared ..).1,Nat.add_comm]

theorem put_balance (p q : P) (n : Nat) (xs : Lots P) :
    balance q (put p n xs) = if q = p then n else balance q xs := by
  change (if p = q then n else 0) + balance q (clear p xs) = _
  rw [(cleared ..).2]
  by_cases e : q = p
  · simp [e]
  simp [e,Ne.symm e]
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
