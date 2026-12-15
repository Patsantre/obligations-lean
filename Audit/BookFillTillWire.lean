import Audit.BookFillTillRead
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open PaymentAllocation RecipientPayment BookRevaluation
variable {P B : Type} [DecidableEq P] [DecidableEq B]
variable (d : Till P B) (t : BookReadings.Terms) (r : Profile)
local notation "G" => d.file
local notation "C" => d.cash
local notation "A" => d.before
local notation "Z" => d.after
local notation "H" => d.file.horizon
local notation "W" => d.file.wires
local notation "X" => d.file.first
local notation "F" => d.file.fx
local notation "R" => d.file.profile
local notation "M" => BookCash.assessment G C A
local notation "D" => docket G d.days
local notation "O" => opening W F
local notation "V" => assess W R O d.transfer d.file.first.day
local notation "J" => tillBlock d
local notation "S" => tillSource d
variable (y : (tillBlock d).values)
local notation "I" => d.file.first.side
set_option maxHeartbeats 1500000

def firstWire :=
  (y .currency).2.2.rubles = .ok ((O).debts I).principal ∧
  (y .wire).day = some (some d.file.first.day) ∧
  (y .fee).debit = d.file.first.amount + d.transfer.fee ∧
  ∃ z, book W R F O X = .ok z ∧
    (y .wire).debts = some (z.debts I,z.debts (DesignatedPayment.other I)) ∧
    (y .fee).result.remaining = z.debts I ∧
    (y .fee).result.unapplied + (O).surplus I = z.surplus I ∧
    (z.debts I).total + d.file.first.amount + (O).surplus I =
      ((O).debts I).total + z.surplus I

theorem first_wire (ok : TillOK d r) (h : Block.solved t r J S y) :
    firstWire d y := by
  have prof := ok.profile
  subst r
  have same := Block.cell_unique t R J S (till_valid d t R ok)
  have cond : conditions G d.days := ok.accepted.2.2.2.2.2.2.2.2
  have mark := cond.2.2.1
  have fx := (BookRevaluation.currency (s := d.sales) R (F I) d.file.first.day
    ((O).units I) I _).mp (mark I)
  obtain ⟨z,run,settle⟩ := BookRevaluation.post W R F O X mark
  obtain ⟨bank,transfer,debts,left,spare,debit⟩ :=
    bank_step W R F O d.transfer d.file.first.day z ok.date (by rw [ok.row]; exact settle)
  have expense := ((Family.witness_iff ..).mp transfer).2 .expenses trivial
  have side : d.transfer.side = I := congrArg BookWires.Row.side ok.row
  have amount : d.transfer.amount = d.file.first.amount := congrArg BookWires.Row.amount ok.row
  unfold firstWire
  rw [same .currency (h .currency) fx,same .wire (h .wire) bank,same .fee (h .fee) expense]
  rw [side] at debts left spare
  rw [amount] at debit
  exact ⟨rfl,ok.date,debit,z,run,debts,left,spare,settle.2.2.2.2.2⟩

end Obligations.Audit.BookFill
