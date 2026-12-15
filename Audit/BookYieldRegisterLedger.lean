import Audit.BookFXRegisterComplete
import Audit.BookYieldTests
namespace Obligations.Audit.BookYieldRegister
open InterestForUse UseInterestConsistency PaymentComponents Consistency Composition
open CurrencyClause (Nominal Rounding Medium)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

structure Version where
  both : Bool
  excluded : Bool
  revised : Option Basis
  start : Nat
  calendar : Nat → Day
  cap : Capitalization
  rounding : Rounding
  prior : Nat
  costs : Nat
  delay : Nat
  paid : Nat

def regime (v : Version) (later : Bool) : Regime :=
  if later then .revised v.revised else .original v.both v.excluded

def debt (v : Version) (n : Nat) : Debt := ⟨v.costs,v.prior,n,v.delay⟩

def sales (n : Nat) : PaymentAllocation.Sales Nat Nat Nat :=
  ⟨1,2,⟨1,3,n,1,.unsecured⟩,⟨2,4,0,1,.unsecured⟩,by change 1 ≠ (2 : Nat);decide⟩

variable (v : Version) (later : Bool) (n d : Nat)
def history : History (sales n) :=
  ⟨⟨.first,⟨⟨⟨n,0⟩,by change n ≤ n*100; omega,Nat.zero_le _⟩,
    {costs := v.costs,useInterest := v.prior,delayInterest := v.delay},{}⟩,v.start⟩,
    regime v later,v.calendar,v.cap,v.rounding,v.paid⟩

def hearing : Assessment (History (sales n)) Unit :=
  ⟨history v later n,⟨d,0⟩,⟨d,0⟩,()⟩

inductive Posting where
  | failed (why : Issue)
  | booked (fee : Nat) (remaining : Debt) (excess : Nat)
  deriving DecidableEq

def post : Posting :=
  match accrued (history v later n) d with
  | .error err => .failed err
  | .ok k =>
    let a := (addInterest (debt v n) k).settle v.paid
    .booked k a.remaining a.unapplied

def balances (v : Version) (n : Nat) : Posting → Except Issue Balances
  | .failed err => .error err
  | .booked k left extra => .ok ⟨addInterest (debt v n) k,left,⟨0,0,0,0⟩,extra⟩

theorem faithful (p q : Posting) : balances v n p = balances v n q ↔ p = q := by
  cases p <;> cases q <;> simp [balances,addInterest,Nat.add_left_cancel_iff]

theorem calculatedExact :
    calculated (history v later n) d = balances v n (post v later n d) := by
  unfold calculated post
  cases accrued (history v later n) d <;> rfl

theorem postExact (p : Posting) :
    Witness period (hearing v later n d) (balances v n p) ↔ p = post v later n d := by
  have valid : period.admissible (hearing v later n d) := by
    change Surety.Moment.before ⟨d,0⟩ ⟨d,0⟩ = false
    simp [Surety.Moment.before]
  constructor
  · intro h
    exact (faithful ..).mp (h.1.1.trans (calculatedExact ..))
  rintro rfl
  obtain ⟨out,h⟩ := period_realizable _ valid
  have e : out = balances v n (post v later n d) := h.1.1.trans (calculatedExact ..)
  exact e ▸ h

theorem conservation (k extra : Nat) (left : Debt) (h : post v later n d = .booked k left extra) :
    left.total + v.paid = (debt v n).total + k + extra := by
  have w := (postExact v later n d _).mpr h.symm
  have e : left.total + v.paid = (addInterest (debt v n) k).total + extra :=
    w.1.2 ⟨_,left,⟨0,0,0,0⟩,extra⟩ rfl
  simp only [Debt.total,addInterest] at *
  omega

end Obligations.Audit.BookYieldRegister
