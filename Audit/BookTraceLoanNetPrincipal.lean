import Audit.BookTraceLoanNetFuture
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

namespace Net
open Surety
variable (t : Terms String Party) (key : String) (creditor : Party) (day : Nat)
  (j : List (Receipt String)) (d : DemandFacts) (n : Nat)

def principalDebt : Debt String Party :=
  ⟨key,t.debtor,creditor,n,{interest := 0 + received j day (fun r => r.debt = key && r.part = .interest)},d⟩

open Lean in
elab "principalDispute%" : term => do
  let name := Name.num `_private.Obligations.Surety 0 ++ `Obligations.Surety.disputedAmount
  return mkConst name

def offset := if t.route == .subsidiary then d.directlyRecoverable else 0

theorem dispute_principal :
    principalDispute% t (principalDebt t key creditor day j d n) day j {secured := key} =
      .ok ((if t.covers .principal then n else 0) - offset t d) := by
  conv => lhs; whnf
  simp [principalDebt,Debt.covered,Pleas.barsSuit,Pleas.recoverable,offset,bind,Except.bind,pure,Except.pure]
  split <;> simp_all

def live := t.effectiveFrom ≤ day && t.activeOn day && t.selects key t.debtor creditor &&
  t.route.ready d && t.covers .principal

def gross := if live t key creditor day d then n - offset t d else 0
def clamp (limit : Option Nat) (a : Nat) := limit.elim a (min a)

theorem available_principal (valid : t.check = .ok ()) (limit : Option Nat) :
    availableImpl% t day [principalDebt t key creditor day j d n] j none none limit =
      .ok (clamp limit (gross t key creditor day d n)) := by
  conv => lhs; whnf
  simp only [valid,bind,Except.bind,pure,Except.pure,List.forIn_cons,List.forIn_nil]
  have dis := dispute_principal t key creditor day j d n
  unfold principalDebt at dis ⊢
  simp only [Option.filter,Option.getD,dis,List.contains, List.elem, Bool.false_eq_true,
    if_false]
  have zero : clamp limit 0 = 0 := by cases limit <;> simp [clamp,Option.elim]
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true]
  split
  · rename_i h
    rcases h with (h|h)|h
    · simp [gross,live,Nat.not_le.mpr h,zero]
    · have off : t.activeOn day = false := by simpa using h
      simp [gross,live,off,zero]
    · simp [h,clamp,Option.elim]
  · rename_i h
    simp only [not_or, Nat.not_lt] at h
    have act : t.activeOn day = true := by simpa using h.1.2
    cases s : t.selects key t.debtor creditor <;> cases r : t.route.ready d <;>
      simp [gross,live,h.1.1,act,s,r,zero]
    split <;> first | rfl | simp only [Nat.zero_sub]; rfl

theorem amount_principal (valid : t.check = .ok ()) :
    t.amount day [principalDebt t key creditor day j d n] j =
      .ok (clamp (t.remainingLimit day j) (gross t key creditor day d n)) := by
  simp only [Terms.amount,Option.map,available_principal t key creditor day j d n valid,Except.map]
  change Except.ok (clamp _ (clamp _ _)) = _
  cases t.remainingLimit day j <;> simp [clamp,Option.elim,Nat.min_assoc]

def effective (l : Loan String Party) (date : Nat) :=
  {l.terms with debtor := (l.succession.atDay l.originalDebtor date).debtor}

theorem assess_principal (l : Loan String Party)
    (valid : (effective l day).check = .ok ()) :
    assess l day d ⟨n,0⟩ =
      .ok (clamp (l.terms.remainingLimit day (l.ledger.map Posting.receipt))
        (gross (effective l day) l.key l.creditor day d n)) := by
  exact congrArg (Except.mapError Problem.surety) (amount_principal (effective l day) l.key
    l.creditor day (l.ledger.map Posting.receipt) d n valid)

end Net
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
