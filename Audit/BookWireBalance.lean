import Audit.BookWireDaily

namespace Obligations.Audit.BookWires
open Consistency Composition PaymentAllocation PaymentComponents DesignatedPayment WireConsistency
open BookPayments BookReadings WireBook
open Surety (Moment)
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B]
  (w : Book s B L)
variable (c : BookPayments.Contract) (h : Horizon)
variable (start : Moment) (rs : List Record) (r : Profile)
local notation "b₀" => principal (Accounts.debt (Book.opening w))
local notation "A" => BookReadings.assess (BookPayments.date h) r
variable (compiled : compile c h start (principal w.opening.debt) (events w h) = .ok rs)

def agrees (book : Nat → Accounts s) (o : BookPayments.Ledger rs) :=
  ∀ i day, paidBy rs o i day + ((book (min day h.cut.day)).debt i).principal =
    (w.opening.debt i).principal

theorem same {o locals} (reviewed : Witness (review rs r) A (o,locals))
    (book : Nat → Accounts s) (ledger : WireBook.Ledger w book) : agrees w h rs book o := by
  intro i day
  have calendar := dated_sum h rs b₀ (in_scope _ _ _ _ _ _ compiled).1 r o locals reviewed i day
  rw [← calendar,cumulative,exact_balance w _ book ledger]
  have ok := compiled
  unfold compile at ok
  split at ok
  · contradiction
  have balance := (daily w c h day i _ start _ rs (in_cut w _ w.rows) ok).2
  rw [gross_eq] at balance
  exact balance

def aligned :=
  w.reading = reading r ∧
  (∀ i, (s.contract i).dueDay = CalendarPaymentInterest.dueDay (calendarCase c b₀) i) ∧
  s.first.security = c.firstSecurity ∧ s.second.security = c.secondSecurity

def bankBase (book : Nat → Accounts s) (i : Side) (day : Nat) :=
  let balance := ((book (min day h.cut.day)).debt i).principal
  if start.day ≤ day ∧ (s.contract i).dueDay ≤ day ∧ balance ≠ 0 then some balance else none

theorem base_eq (link : aligned w c r) {o book} (matchLedger : agrees w h rs book o)
    (i : Side) (day : Nat) :
    baseAt c start b₀ rs o i day = bankBase h start book i day := by
  have init : component b₀ i = (w.opening.debt i).principal := by cases i <;> rfl
  unfold bankBase baseAt
  rw [link.2.1,init,← matchLedger i day,Nat.add_sub_cancel_left]

def complete := ∀ x ∈ w.rows, legalDay x.wire w.reading ≠ none

def route :=
  if w.rows.any (fun x => (legalDay x.wire w.reading).isNone) then none else some (events w h)

theorem gap_iff : route w h = none ↔
    ∃ x ∈ w.rows, x.wire.payerBank = x.wire.creditorBank ∧ w.reading = .sarbash := by
  have decid (x : Entry K B L) :
      (if x.wire.payerBank = x.wire.creditorBank then none else
        some x.wire.creditedToCreditorBank).isNone = true ↔
          x.wire.payerBank = x.wire.creditorBank := by split <;> simp_all
  simp only [route,ite_eq_left_iff,List.any_eq_true]
  cases w.reading <;> simp [legalDay,decid]

theorem route_iff : route w h = some (events w h) ↔ complete w := by
  have fact (v : Option (Option Nat)) : v.isNone = false ↔ v ≠ none := by cases v <;> simp
  simp [route,complete,fact]

theorem missing : route w h = none ↔ ¬ ∃ book, WireBook.Ledger w book := by
  rw [ledger_iff]
  change _ ↔ ¬ complete w
  rw [← route_iff w h]
  unfold route
  split <;> simp

end Obligations.Audit.BookWires
