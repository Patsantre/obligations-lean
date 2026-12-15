import Audit.BookFillReceiptBalance
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)
variable (b other : Nat) (c : BookPayments.Contract) (a : Nat)
  (out : PostedPayments Id Party) (cut : Moment) (day amount : Nat)
variable (x : Option Nat) (comparison : Nat)
variable (u : PerformerConsistency.History Id Party) (f : Moment → Responsibility.Facts Id)
  (closed : Option Moment)
variable (hearing : Surety.Hearing Id Party) (pool : Surety.Balances) (cash : Nat)
variable (onDay : Nat) (d : Surety.Distribution)
local notation "B" => receive out onDay d

structure Realized : Prop where
  valid : out.file.terms.check = .ok ()
  afterInterest : q.interest.cut.day < onDay
  booked : onDay ≤ cut.day
  ended : cut.day ≤ day
  start : accounts out p.suretyPayment.day = pool
  atReceipt : accounts out onDay = pool
  split : pool.distribute cash (choose q.reading terms .priority) = .ok d
  dueNow : (B).file.collectiblePrincipal day p.demand none p.imputation = .ok amount

theorem realized_balances (run : p.post = .ok out) (link : sameClaim p q out)
    (sale : Realized p q terms out cut day amount pool cash onDay d) :
    bookBalance p B = .ok pool ∧ (B).file.balances onDay = .ok d.remaining ∧
    d.toCreditor + d.toSurety + d.surplus = cash ∧
    payout terms pool cash q.reading = some d := by
  have sel := (BookChronology.posted p out run).1
  have rebuild (t : Nat) := accounts_exact B t sale.valid sel
  have prior := Nat.lt_trans link.2.2.2.1 sale.afterInterest
  obtain ⟨eq,a₁,a₂⟩ := Surety.distributionConserves _ _ _ _ sale.split
  unfold bookBalance payout
  rw [rebuild,rebuild,accounts_move,accounts_move,sale.start,sale.atReceipt,sale.split]
  simp only [if_neg (Nat.not_le_of_lt prior),if_pos (Nat.le_refl onDay),Nat.sub_zero,Except.toOption]
  have x₁ : pool.originalCreditor - d.toCreditor = d.remaining.originalCreditor := by omega
  have x₂ : pool.surety - d.toSurety = d.remaining.surety := by omega
  rw [x₁,x₂]
  exact ⟨trivial,rfl,eq,trivial⟩

theorem before_receipt (t : Nat) (prior : t < onDay) :
    accounts B t = accounts out t ∧ (position B t).due = (position out t).due := by
  rw [accounts_move,(credit_position out onDay t d).2]
  simp [Nat.not_le_of_lt prior]

end Obligations.Audit.BookFill
