import Audit.BookFillExchangeJoin
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookLodging
variable {P : Type} [DecidableEq P] {bill : BookDeposit.Ledger P} {w : GroupFile bill}
variable (e : ExchangeCase w) (t : BookReadings.Terms) (r : Profile)
local notation "D" => e.order.asOf
local notation "F" => e.full
local notation "J" => exchangeBlock P
local notation "S" => exchangeSource e
variable (job : WorkCase P) (ys : (groupBlock w).values) (y : (exchangeBlock P).values)

def restoredBalance :=
  BookLodging.post w.pool w.order = some 0 ∧
  BookLodging.post w.pool e.order = some job.file.amount ∧
  e.order ≠ w.order ∧
  job.file.amount + e.receipt.credited D = (ys .deposit).credited ∧
  e.paid + job.file.amount = bill.price ∧
  y .reciprocal job.file.amount ∧
  (∀ q, job.file.amount < q → ¬ y .reciprocal q) ∧
  job.file.buyer = bill.buyer ∧ job.file.seller = bill.seller ∧
  job.file.formed = D ∧ job.file.formed < job.file.requested

theorem restored (link : Continuation e job) (bound : bill.plan.paid ≤ bill.price)
    (original : Block.solved t r (groupBlock w) (groupSource w) ys)
    (branch : Block.solved t r J S y) : restoredBalance e job ys y := by
  have law := (exchange_read e t r y bound branch).1
  have settled := (closed_group w t r ys original).1
  have total := invoice_closed w t r ys original bound
  have current := e.total bound
  have pos := job.file.positive
  have eq := link.sum
  have posted := e.posted
  rw [← eq] at posted current
  refine ⟨settled,posted,?_,?_,current,(law _).mpr ⟨pos,Nat.le_of_eq eq⟩,?_,link.buyer,link.seller,
    link.date,Nat.lt_of_le_of_lt job.file.ordered job.file.missed⟩
  · intro same
    rw [same,settled] at posted
    exact (Nat.ne_of_gt pos) (Option.some.inj posted).symm
  · unfold ExchangeCase.paid at current
    omega
  · intro q larger yes
    exact Nat.not_lt_of_ge ((law q).mp yes).2 (eq ▸ larger)

end Obligations.Audit.BookFill
