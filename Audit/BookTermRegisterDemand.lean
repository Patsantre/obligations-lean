import Audit.BookTermRegisterAdvance
namespace Obligations.Audit.BookTermRegister
open PerformanceTerm ReciprocalPerformance BookClock BookReceipt RecipientPayment
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

variable (v : Version) (d : Nat)

def demand : Schedule :=
  (observed v.demand d).elim .awaitingDemand fun t => .determined (v.period.window v.cal t)

def delay := decide (v.reasonable < d) && !v.displaced && (observed v.demand d).isNone

def ask : Branch := (demand v d,delay v d)

def responds (y : Branch) :=
  let term := Term.onDemand v.demand v.period
  term.schedule v.cal d = y.1 ∧
  ∀ offered refused, term.creditorDelayOnRefusal d v.reasonable v.displaced offered refused =
    (y.2 && offered && refused)

theorem demandExact (y : Branch) : responds v d y ↔ y = ask v d := by
  have all (a b : Bool) :
      (Term.onDemand v.demand v.period).creditorDelayOnRefusal d v.reasonable v.displaced a b =
      (delay v d && a && b) := by
    apply Bool.eq_iff_iff.mpr
    rw [inactive v.cal]
    rw [demand_schedule]
    cases e : observed v.demand d <;> simp [delay,e,and_assoc,and_comm,and_left_comm]
  rcases y with ⟨s,w⟩
  simp only [responds,ask,Prod.mk.injEq,all,demand,demand_schedule]
  constructor
  · rintro ⟨k,f⟩
    exact ⟨k.symm,by simpa using (f true true).symm⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl,fun _ _ => rfl⟩

theorem sevenThirty (k : Nat) (h : observed v.demand d = some k) :
    ask {v with period := generalDemand} d = ask {v with period := loanDemand} d ↔
      ∀ i, k + 7 ≤ i → i < k + 30 → i ∈ v.cal.closedDays := by
  rw [← allowances v.cal v.demand d k h,demand_schedule,demand_schedule]
  simp [ask,demand,delay]

abbrev Entry := Branch × Branch × Branch
def entry (x : Ledger) (v : Version) (d : Nat) : Entry :=
  (outcome x v false d,outcome x v true d,ask v d)

def answers (x : Ledger) (v : Version) (d : Nat) (e : Entry) :=
  complies x v false d e.1 ∧ complies x v true d e.2.1 ∧ responds v d e.2.2

theorem answersExact (x : Ledger) (v : Version) (d : Nat) (e : Entry) :
    answers x v d e ↔ e = entry x v d := by
  rcases e with ⟨_,_,_⟩
  simp only [answers,compliesExact,demandExact,entry,Prod.mk.injEq]

end Obligations.Audit.BookTermRegister
