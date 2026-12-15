import Audit.BookTraceLoanDueAll
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Capital
open Surety.Deadline Surety.Lifecycle

namespace Due
open Surety Surety.Change BookBands Linked
variable (l : Loan String Party) (day : Nat) (m : Moment)

open Net
variable (d : DemandFacts)

variable (out : PostedPayments String Party) (c : Contract)
theorem validated (ok : loadLoan out c = .ok l) :
    checkLoan l = .ok () := by
  simp only [loadLoan,fromFile,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals
    cases ok
    unfold checkLoan
    assumption

theorem checked (ok : checkLoan l = .ok ()) :
    l.terms.check = .ok () ∧ l.originalDebtor = l.terms.debtor := by
  unfold checkLoan at ok
  conv at ok => lhs; whnf
  cases t : l.terms.check with
  | error why => simp [t,bind,Except.bind,Except.mapError] at ok
  | ok x =>
    refine ⟨rfl,?_⟩
    apply Classical.byContradiction
    intro h
    simp [t,bind,Except.bind,Except.mapError,Terms.selects,h] at ok

open Lean in
elab "dueInterest%" : term => do
  let name := Name.num `_private.Obligations.SuretyLifecycle 0 ++ `Obligations.Surety.Lifecycle.Loan.interest
  return mkConst name

theorem free_interest (b : Tranche) (zeroEnd : b.interestThrough = 0) (own : Bool) :
    dueInterest% l b day own = .ok 0 := by
  conv => lhs; whnf
  generalize instDecidableEqBool (decide (min day b.interestThrough ≤ l.opened.serial) ||
      decide (b.initial.annualBps = 0) && !b.change.any (fun a => decide (a.revised.annualBps > 0))) true = dec
  cases dec with
  | isTrue h => rfl
  | isFalse h => simp [zeroEnd] at h

theorem slice_ok (b : Tranche) (none : b.change = Option.none) (zeroEnd : b.interestThrough = 0)
    (cut : l.endEvent = .debtorLiquidated m) (free : l.refusals = []) :
    ∃ a, l.slice b day = .ok a := by
  simp only [Loan.slice,cut,none,Option.elim,free,free_interest l _ b zeroEnd,
    List.forIn_nil,bne_self_eq_false,Bool.false_and,Bool.false_eq_true,if_false,bind,Except.bind,pure,Except.pure]
  repeat' first | exact ⟨_,rfl⟩ | split
end Due
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
