import Audit.BookFillPluralLaw
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookCoDebtors BookLodging PluralObligation
variable {P : Type} [DecidableEq P] {price : BookDeposit.Ledger P}
variable (w : GroupFile price) (t : BookReadings.Terms) (r : Profile)
local notation "XG" => w.group
local notation "O" => BookDeposit.totals price
local notation "J" => groupBlock w
local notation "I" => groupSource w
variable (y : (groupBlock w).values)

def incomeMode : Deposit.IncomeReading :=
  if r.legalIncome then .legalRule else .sarbashProposal

def incomeGap :=
  ((J).cell .deposit).model.gap (Block.request t r J I .deposit) ()

theorem income_read (h : Block.solved t r J I y) :
    (y .deposit).income = w.receipt.incomePaidTo w.order.asOf w.order.yieldAmount (incomeMode r) ∧
    (incomeGap w t r ↔ DepositConsistency.location w.receipt w.order.asOf = .creditor ∧
      r.legalIncome = true ∧ ¬ (w.order.edition = .sinceJune2018 ∧ w.venue = .notary)) := by
  refine ⟨(h .deposit).1.2.2.2.2.trans (DepositConsistency.income_matches _ _ _ _).symm,?_⟩
  change (DepositConsistency.location w.receipt w.order.asOf = .creditor ∧
    incomeMode r = .legalRule ∧ ¬ (w.receipt.edition = .sinceJune2018 ∧ w.venue = .notary)) ↔ _
  rw [(BookLodging.accepted w.lodged.2.1).2.2]
  cases flag : r.legalIncome <;> simp [incomeMode,flag]

theorem closed_group (h : Block.solved t r J I y) :
    BookLodging.post w.pool w.order = some 0 ∧
    BookCoDebtors.credited w.group + (y .deposit).credited = (O).due ∧
    (y .recourse).externalBalance = 0 := by
  have bal := shared_balance w t r y h
  refine ⟨(post_exact ..).mpr ⟨w.receipt,(deposit_exact ..).mpr ⟨w.lodged,?_⟩⟩,
    (Nat.add_comm ..).trans bal.2.2.2.1,bal.2.2.2.2.2.1⟩
  simp [BookLodging.due,w.paid]

theorem invoice_closed (h : Block.solved t r J I y) (bound : price.plan.paid ≤ price.price) :
    price.plan.paid + (O).used + BookCoDebtors.credited w.group + (y .deposit).credited = price.price := by
  have full := (closed_group w t r y h).2.1
  rw [Nat.add_assoc,full]
  exact (BookDeposit.summary price bound).2.2.1

theorem no_stale_balance (l : BookBank.Ledger P) (link : linkedPrice l price)
    (h : Block.solved t r J I y) :
    ¬ (BookCoDebtors.credited w.group + (y .deposit).credited + l.balance = (O).due) := by
  have pos := w.group.positive
  have bank : (O).due = l.balance := link.2.2.2.2.2
  rw [(closed_group w t r y h).2.1]
  omega

end Obligations.Audit.BookFill
