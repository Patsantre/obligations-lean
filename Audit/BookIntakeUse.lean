import Audit.BookIntakeWire
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace Desk
open PaymentAllocation DesignatedPayment BookRevaluation BookPayments
variable {Bank : Type} [DecidableEq Bank] (d : Till Party Bank)
local notation "G" => d.file
local notation "C" => d.cash
local notation "W" => d.file.wires
local notation "H" => d.file.horizon
local notation "R" => d.file.profile
local notation "X" => d.file.first
local notation "Q" => BookRevaluation.docket d.file d.days
set_option maxHeartbeats 600000

def snapshot {K P I : Type} {s : Sales K P I} (a : InterestForUse.Account s) :=
  (a.side,a.accounts.prices.balances,a.accounts.first,a.accounts.second,a.throughDay)

local instance accountEq {K P I : Type} {s : Sales K P I} : DecidableEq (InterestForUse.Account s) :=
  fun a b => decidable_of_iff (snapshot a = snapshot b) (by
    rcases a with ⟨_,⟨⟨_,_,_⟩,_,_⟩,_⟩
    rcases b with ⟨_,⟨⟨_,_,_⟩,_,_⟩,_⟩
    simp [snapshot,and_assoc])

def useTest :=
  decide ((BookWires.collect W d.file.horizon.cut.day d.file.wires.rows).head? = some X ∧
    d.file.horizon.known.before d.file.horizon.cut = false ∧
    (UseInterestConsistency.close (BookUse.input H d.file.previous d.file.useTerms X).history
      d.file.first.day).toOption = some ⟨d.file.first.side,d.file.wires.opening,d.file.first.day⟩)

theorem use_exact : useTest d = true ↔ BookUse.ready W H d.file.previous d.file.useTerms X := by
  simp only [useTest,BookUse.ready,decide_eq_true_iff,ok_option]

def markTest :=
  let a := opening W d.file.fx
  decide (∀ i, (BookRevaluation.value R (d.file.fx i) d.file.first.day (a.units i)).toOption =
    some (a.debts i).principal)

theorem mark_exact : markTest d = true ↔ marked R d.file.fx (opening W d.file.fx) d.file.first.day := by
  simp only [markTest,marked,decide_eq_true_iff,ok_option]

def periodTest :=
  decide (d.cash.handover.cash.day ≤ d.file.horizon.cut.day ∧ d.file.first.day ≤ BookCash.stamp G C ∧
    BookCash.ordered 0 (BookWires.collect W d.file.horizon.cut.day d.file.wires.rows) = true ∧
    (d.file.wires.rows.map WireBook.Entry.id).contains d.cash.receiptId = false ∧
    d.file.interest.file.receipts.any (fun x => x.id == d.cash.receiptId) = false)

@[noinline, nospecialize] def bookTest {K P I B L U V : Type} {s : Sales K P I}
    [DecidableEq K] [DecidableEq B] [DecidableEq P]
    (g : Dossier s B L) (c : BookCash.Cash s U V) (x y : BookRevaluation.Position) :=
  decide ((BookCash.before g c).toOption = some x ∧ (BookCash.insert g c x).toOption = some y)

def accountingTest :=
  bookTest G C d.before d.after && periodTest d && wiresTest d &&
    useTest d && markTest d && courtTest Q

end Desk

end Obligations.Audit.BookFill.Intake
