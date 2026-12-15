import Audit.BookWarningChoice
namespace Obligations.Audit.BookWarning
open Surety
variable {K P : Type} [DecidableEq K] [DecidableEq P]

theorem elected (p : ConsecutivePayments K P) (n : PaymentNotice) (day : Nat)
    (r : Surety.Remedy) (out : PostedPayments K P) (posted : p.post = .ok out)
    (date : p.suretyPayment.day ≤ day) (repeatPaid : 0 < out.repeated)
    (miss : n.awareness p.debtorPayment.day p.suretyPayment.day = .uninformed) :
    (p.elect n day r).toOption.map view = some (initial day out.repeated r) := by
  simp [ConsecutivePayments.elect,posted,Nat.not_lt_of_ge date,Nat.ne_of_gt repeatPaid,
    miss,Except.mapError,bind,Except.bind,pure,Except.pure,Except.toOption,view,initial]

theorem ledger_iff (p : ConsecutivePayments K P) (n : PaymentNotice) (day : Nat)
    (r : Surety.Remedy) (out : PostedPayments K P) (posted : p.post = .ok out)
    (date : p.suretyPayment.day ≤ day) (repeatPaid : 0 < out.repeated)
    (miss : n.awareness p.debtorPayment.day p.suretyPayment.day = .uninformed)
    (es : List Transfer) :
    (∃ a b, p.elect n day r = .ok a ∧ ledger a es = some b) ↔
      works day out.repeated es r := by
  have h := elected p n day r out posted date repeatPaid miss
  cases e : p.elect n day r with
  | error _ => rw [e] at h; contradiction
  | ok a =>
    rw [e] at h
    change some (view a) = _ at h
    unfold works
    rw [← Option.some.inj h,← faithful]
    cases z : ledger a es <;> simp [z]

end Obligations.Audit.BookWarning
