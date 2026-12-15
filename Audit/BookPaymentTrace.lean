import Audit.BookPaymentRun

namespace Obligations.Audit.BookPayments
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open PerformanceTerm DatedPaymentConsistency Paragraphs RegistryIdentity BookReadings
open PartialPerformanceConsistency (partialOffer)
open Surety (Moment)
open PaymentHistoryConsistency (Receipt PaymentTrace)
open PaymentDirectionConsistency (admissible_of_credit)
abbrev State := PaymentHistoryConsistency.Account
variable (h : Horizon) (clock : h.known.before h.cut = false)
  (start : Moment) (b : Amounts) (rs : List Record) (linked : Linked h start b rs)

def advance (a : State) (r : Record) : State :=
  ⟨remaining r,a.unapplied + r.payment.unapplied,
    fun s => ⟨r.file.cut,component r.payment.shares s⟩ :: a.rows s⟩

def initial (balances : Amounts) : State := ⟨balances,0,fun _ => []⟩
def finish (a : State) (rows : List Record) := rows.foldl advance a

theorem ordered : PaymentHistoryConsistency.orderedFrom start (rs.map receipt) := by
  induction rs generalizing start b with
  | nil => trivial
  | cons r rs ih => exact ⟨linked.1,ih _ _ linked.2.2.2.2⟩

theorem clocks (r : Record) (m : r ∈ rs) :
    h.cut.before r.file.cut = false ∧ r.file.known = h.known ∧ valid r.file := by
  induction rs generalizing start b with
  | nil => contradiction
  | cons x xs ih =>
    cases m with
    | head =>
      have le := linked.2.1
      have seen := linked.2.2.1
      have date : r.file.known.before r.file.cut = false :=
        seen.symm ▸ DatedObservations.le_trans le clock
      exact ⟨le,seen,admissible_of_credit (received r.file) date r.payment r.run⟩
    | tail _ mem => exact ih _ _ linked.2.2.2.2 mem

theorem trace (a : State) (eq : a.remaining = b) :
    PaymentTrace h.cut h.known a (rs.map receipt) (finish a rs) := by
  induction rs generalizing a start b with
  | nil => exact .nil _
  | cons r rs ih =>
    obtain ⟨prior,unused,entries⟩ := a
    have same : r.file.payment.balances = prior := linked.2.2.2.1.trans eq.symm
    subst prior
    let a : State := ⟨r.file.payment.balances,unused,entries⟩
    let p : Assessment PaymentConsistency.History Unit :=
      ⟨⟨a.remaining,r.file.payment.paid,order r.file⟩,h.cut,h.known,()⟩
    have w := posted_witness p (admissible_of_credit p clock r.payment r.run) r.payment r.run
    refine PaymentTrace.entry (next := advance a r) linked.2.1 _ _ w ?_ rfl ?_
      (ih _ _ linked.2.2.2.2 _ rfl)
    · intro s; cases s <;> rfl
    · intro s; cases s <;> rfl

end Obligations.Audit.BookPayments
