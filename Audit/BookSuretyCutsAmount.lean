import Audit.BookPenaltyCutsComplete
import Audit.BookTraceLoanNetPrincipal
import Audit.BookGuarantorTests
namespace Obligations.Audit.BookSuretyCuts
open Surety BookGuarantor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {K P : Type} [DecidableEq K] [DecidableEq P]

structure Bond (K P : Type) where
  terms : Terms K P
  ledger : List (Receipt K)
  demand : DemandFacts
  loss : Impairment

variable (b : Bond K P) (key : K) (debtor creditor : P) (day price loss k : Nat)

def invoice : Debt K P :=
  ⟨key,debtor,creditor,price,{compensation := Penalty.DamagesRule.offset.split k loss},b.demand⟩

def posted (c : Component) := received b.ledger day (fun r => r.debt = key && r.part = c)

def subtotal :=
  (if b.terms.covers .principal then price else 0) +
  (if b.terms.covers .penalty then k - posted b key day .penalty else 0) +
  (if b.terms.covers .damages then loss - k - posted b key day .damages else 0)

def direct := if b.terms.route == .subsidiary then b.demand.directlyRecoverable else 0

theorem dispute :
    principalDispute% b.terms (invoice b key debtor creditor price loss k) day b.ledger
      {secured := key} = .ok (subtotal b key day price loss k - direct b) := by
  conv => lhs; whnf
  simp [invoice,Debt.covered,Pleas.barsSuit,Pleas.recoverable,direct,subtotal,posted,
    bind,Except.bind,pure,Except.pure]
  split <;> simp_all

def live := b.terms.effectiveFrom ≤ day && b.terms.activeOn day &&
  b.terms.selects key debtor creditor && b.terms.route.ready b.demand

def available := if live b key debtor creditor day then subtotal b key day price loss k - direct b else 0

def cap (l : Option Nat) (n : Nat) := l.elim n (min n)
def netDebt (e : Impairment) (citizen : Bool) (n : Nat) := n - e.release citizen n

theorem single (valid : b.terms.check = .ok ()) (limit : Option Nat) :
    availableImpl% b.terms day [invoice b key debtor creditor price loss k] b.ledger
      (some (key,b.loss)) none limit =
    .ok (netDebt b.loss b.terms.citizen (cap limit (available b key debtor creditor day price loss k))) := by
  conv => lhs; whnf
  simp only [valid,bind,Except.bind,pure,Except.pure,List.forIn_cons,List.forIn_nil]
  have dis := dispute b key debtor creditor day price loss k
  unfold invoice at dis ⊢
  simp only [Option.filter,Option.getD,dis,List.contains,List.elem,Bool.false_eq_true,if_false]
  have zero : cap limit 0 = 0 := by cases limit <;> simp [cap,Option.elim]
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true]
  split
  · rename_i h
    rcases h with (h|h)|h
    · simp [available,live,Nat.not_le.mpr h,zero,netDebt]
    · have off : b.terms.activeOn day = false := by simpa using h
      simp [available,live,off,zero,netDebt]
    · simp [h,cap,Option.elim,netDebt]
  · rename_i h
    simp only [not_or, Nat.not_lt] at h
    have act : b.terms.activeOn day = true := by simpa using h.1.2
    cases s : b.terms.selects key debtor creditor <;> cases r : b.terms.route.ready b.demand <;>
      simp [available,live,h.1.1,act,s,r,zero,netDebt]
    rfl

def exposure := BookGuarantor.bounded b.terms day b.ledger (available b key debtor creditor day price loss k)
def due := netDebt b.loss b.terms.citizen (exposure b key debtor creditor day price loss k)

theorem amount (valid : formed b.terms) :
    b.terms.amount day [invoice b key debtor creditor price loss k] b.ledger (some (key,b.loss)) =
      .ok (due b key debtor creditor day price loss k) := by
  simp only [Terms.amount,Option.map,single b key debtor creditor day price loss k
    ((form_iff _).mpr valid),Except.map]
  change Except.ok (cap _ (netDebt _ _ (cap _ _))) = _
  unfold due exposure bounded cap netDebt
  cases b.terms.remainingLimit day b.ledger <;> simp [Option.elim]
  omega

end Obligations.Audit.BookSuretyCuts
