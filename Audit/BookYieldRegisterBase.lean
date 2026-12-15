import Audit.BookYieldRegisterMissing
namespace Obligations.Audit.BookYieldRegister
open InterestForUse UseInterestConsistency PaymentComponents Consistency Composition
open CurrencyClause (Nominal Rounding Medium)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

variable (v : Version) (later : Bool) (n d : Nat)
def active := v.start < d ∧ (regime v later).benchmark.isNone = false
instance : Decidable (active v later d) := by unfold active;infer_instance

def lifted (cap : Capitalization) (prev : Nat) :=
  match cap with
  | .noClause => false
  | .stipulated a k =>
      decide ((a = Agreement.bankDeposit ∨ a = Agreement.businessOfBoth) ∧ 0 < k ∧ k ≤ prev)

def raised := decide (active v later d) && lifted v.cap v.prior

theorem raisedExact :
    raised v later d = true ↔ active v later d ∧
      ∃ k, v.cap.base (debt v n) = .ok k ∧ n < k := by
  rw [raised,Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro _
  cases v.cap with
  | noClause => simp [lifted,Capitalization.base,debt]
  | stipulated a k =>
    rw [lifted,decide_eq_true_eq]
    exact (BookYield.increased (debt v n) a k).symm

theorem baseOK (k : Nat) (h : v.cap.base (debt v n) = .ok k) : n ≤ k := by
  cases e : v.cap with
  | noClause => rw [e] at h; exact Nat.le_of_eq (Except.ok.inj h)
  | stipulated a m =>
    cases a <;> by_cases p : m ≤ v.prior <;> simp [e,Capitalization.base,debt,p] at h <;> omega

theorem failure (e : Issue) :
    post v later n d = .failed e ↔ accrued (history v later n) d = .error e := by
  unfold post
  cases accrued (history v later n) d <;> simp

theorem invalidBase :
    active v later d ∧ v.cap.base (debt v n) = .error .insufficientAccruedInterest →
      post v later n d = .failed .insufficientAccruedInterest := by
  rintro ⟨⟨lt,on⟩,h⟩
  rw [failure]
  simp [accrued,history,show (history v later n).opening.throughDay = v.start from rfl,
    Nat.not_lt_of_ge (Nat.le_of_lt lt),Ne.symm (Nat.ne_of_lt lt),on,bind,Except.bind,pure,Except.pure,
    DesignatedPayment.Accounts.debt,debt] at *
  rw [h]

theorem missingExact (pos : 0 < n) :
    post v later n d = .failed .rateMissing ↔ active v later d ∧
      (∃ a, v.cap.base (debt v n) = .ok a) ∧
      ∃ i, v.start < i ∧ i ≤ d ∧ missing (regime v later) (v.calendar i) := by
  rw [failure]
  have closed : (history v later n).opening.throughDay = v.start := rfl
  have same : (history v later n).opening.accounts.debt (history v later n).opening.side = debt v n := rfl
  have mode : (history v later n).regime = regime v later := rfl
  unfold accrued active
  by_cases rev : d < v.start
  · simp [closed,rev,Nat.not_lt_of_ge (Nat.le_of_lt rev),bind,Except.bind,throw,MonadExcept.throw]
  by_cases equal : d = v.start
  · simp [closed,equal,bind,Except.bind,pure,Except.pure]
  have lt : v.start < d := by omega
  by_cases off : (regime v later).benchmark.isNone = true
  · simp [closed,mode,off,rev,bind,Except.bind,pure,Except.pure]
  have on := Bool.eq_false_iff.mpr off
  simp only [closed,mode,same,show (history v later n).calendar = v.calendar from rfl,
    rev,equal,on,lt,if_false,if_true,decide_eq_false equal,Bool.false_or,true_and,bind,Except.bind,pure,Except.pure]
  cases b : v.cap.base (debt v n) with
  | error err =>
    have no : err ≠ .rateMissing := by
      cases e : v.cap with
      | noClause => rw [e] at b; contradiction
      | stipulated a k =>
        cases a <;> by_cases p : k ≤ v.prior <;>
          simp [e,Capitalization.base,debt,p] at b <;> simp [← b]
    simp [history,same,debt,DesignatedPayment.Accounts.debt] at b ⊢
    simp [b,no]
  | ok k =>
    have nz := Nat.ne_of_gt (Nat.lt_of_lt_of_le pos (baseOK v n k b))
    have key := daysMissing k (regime v later) v.calendar v.start d
    rw [and_iff_right nz] at key
    rw [← key]
    simp only [show (history v later n).capitalization = v.cap from rfl,b]
    cases accrueDays v.start d (fun i => interestOnDay k (regime v later) (v.calendar i)) with
    | error err => simp
    | ok value =>
      cases kq : value.quote .one (history v later n).rounding <;> simp [kq,throw,MonadExcept.throw]
      exact fun h => by cases h

end Obligations.Audit.BookYieldRegister
