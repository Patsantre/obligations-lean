import Audit.BookPaymentHistory

namespace Obligations.Audit.BookPayments
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open PerformanceTerm DatedPaymentConsistency Paragraphs RegistryIdentity BookReadings
open PartialPerformanceConsistency (partialOffer)
open Surety (Moment)
open PaymentHistoryConsistency (Receipt PaymentTrace)
open PaymentDirectionConsistency (admissible_of_credit)

def total : (rs : List Record) → (Fin rs.length → Nat) → Nat
  | [],_ => 0
  | _::rs,f => f ⟨0,Nat.zero_lt_succ _⟩ + total rs (fun i => f i.succ)

def count (rs : List Record) (v : Record → Nat) := total rs (fun i => v (rows rs i))

theorem cons (r : Record) (rs : List Record) (v : Record → Nat) :
    count (r::rs) v = v r + count rs v := rfl

theorem credit_sum (h : Horizon) (start : Moment) (b : Amounts) (rs : List Record)
    (link : Linked h start b rs) (a : State) (initialEq : a.remaining = b) (s : Side) :
    count rs (fun r => component r.payment.shares s) + component (finish a rs).remaining s =
      component b s := by
  induction rs generalizing start a b with
  | nil => exact (Nat.zero_add _).trans (congrArg (fun x => component x s) initialEq)
  | cons r rs ih =>
    rw [cons,Nat.add_assoc]
    have tail := ih _ _ link.2.2.2.2 (advance a r) rfl
    change _ + (_ + component (finish (advance a r) rs).remaining s) = _
    rw [tail,← link.2.2.2.1]
    cases s
    · exact Nat.add_sub_of_le r.payment.withinFirst
    · exact Nat.add_sub_of_le r.payment.withinSecond

theorem excess_sum (rs : List Record) (a : State) :
    a.unapplied + count rs (fun r => r.file.payment.paid - r.payment.shares.total) =
      (finish a rs).unapplied := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    rw [cons,← Nat.add_assoc]
    have e : r.file.payment.paid - r.payment.shares.total = r.payment.unapplied := by
      have eq := r.payment.accountedFor
      omega
    rw [e]
    exact ih (advance a r)

abbrev Ledger (rs : List Record) :=
  ParagraphFields.Outcome (Fin rs.length × Field) (fun k => Value k.2)

def sums (rs : List Record) (b : Amounts) (o : Ledger rs) (a : State) :=
  (∀ s, total rs (fun i => o (i,.credited s)) + component a.remaining s = component b s) ∧
  total rs (fun i => o (i,.excess)) = a.unapplied

variable (c : Contract) (h : Horizon) (start : Moment) (b : Amounts)
  (xs : List Transfer) (rs : List Record) (ok : compile c h start b xs = .ok rs)

def review (r : Profile) :=
  registry (refs (rows rs)) (plan (rows rs)) (domain (scope (rows rs)) r)

theorem totals (r : Profile) (o : Ledger rs) (locals)
    (w : Witness (review rs r) (assess (date h) r) (o,locals)) :
    sums rs b o (finish (initial b) rs) := by
  have allowed := in_scope _ _ _ _ _ _ ok
  have link := (checked _ _ _ _ _ _ ok).2.2.1
  obtain ⟨vs,_,rfl⟩ := (BookPayments.exact (rows rs) allowed.1 (assess (date h) r)
    (domain (scope (rows rs)) r) o).mp ⟨locals,w⟩
  refine ⟨credit_sum h start b rs link (initial b) rfl,?_⟩
  have sum := excess_sum rs (initial b)
  exact (Nat.zero_add _).symm.trans sum

end Obligations.Audit.BookPayments
