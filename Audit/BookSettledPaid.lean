import Audit.BookSettledScope
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Party : Type}
variable [DecidableEq Party]
  (p : ConsecutivePayments String Party) (q : BookSanctions.Case String Party)
  (terms : Terms) (xs : Lawsuits String Party)
variable (b other : Nat) (c : BookPayments.Contract) (a : Nat)
  (out : PostedPayments String Party) (cut : Moment) (day amount : Nat)
variable (x : Option Nat) (comparison : Nat)
variable (u : PerformerConsistency.History String Party) (f : Moment → Responsibility.Facts String)
  (closed : Option Moment)
variable (hearing : Surety.Hearing String Party) (pool : Surety.Balances) (cash : Nat)
variable (onDay : Nat) (d : Surety.Distribution)
variable (court : PostedPayments String Party)
local notation "B" => court
variable (m : Resale String Party)
variable (g : DealFacts String Party) (acct : Collection String Party d)
variable (bank : BookBankGap.Case) (gap : Option Int)
variable {K : Type} [DecidableEq K] (grp : Block K) (src : grp.Source)
variable (endFile : Finale Party) (last : LastGroup grp)
local notation "S" => closeRows endFile grp last
local notation "T" => Block.add grp src S


local notation "A" => withBank bank gap T
local notation "J" => withTitle p d m onDay cut g acct A
local notation "Y" => plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (datedBond p hearing out pool cash onDay (withIV p b cut d m J)))))
local notation "D" => rest terms Y
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
local notation "Plan" => BookColumns.plan R W
local notation "Mark" => BookBasis.docketMark (X := _) court cut day amount

def settled101 := BookSettled.checked R (Plan) (Mark) q.reading (histories cut day) (BookSettled.keep true)

theorem paid_certificate (h : dated105 p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d court m g acct bank gap grp src endFile last) :
    settled101 p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d court m g acct bank gap grp src endFile last :=
  BookSettled.project R (Plan) (Mark) q.reading (histories cut day) (BookSettled.keep true) h

end Obligations.Audit.BookFill
