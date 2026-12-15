import Audit.BookFillTillWire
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

structure TillLink (q : BookSanctions.Case String P) : Prop where
  checked : TillOK d q.reading
  hearing : BookSanctions.hearing D = BookSanctions.hearing q
  record : (D).terms.record = q.terms.record
  filed : (BookSanctions.hearing D).readFiled (BookSanctions.file D) =
    (BookSanctions.hearing q).readFiled (BookSanctions.file q)

theorem till_choice (q : BookSanctions.Case String P) (link : TillLink d q) (x : Option Nat) :
    BookSanctions.allowed D x ↔ BookSanctions.allowed q x := by
  unfold BookSanctions.allowed
  rw [link.filed,link.hearing,link.record]

def tillLaw (choice : Option Nat) :=
  firstWire d y ∧ BookCash.refusalLaw G d.days d.refusal (y .early) ∧
  (y .recipient).credited = (BookCash.payment G C).amount ∧
  (y .recipient).designated = d.after.debts d.cash.tender.contract ∧
  (y .payer).sellerPrincipal = (y .recipient).designated.principal ∧
  (y .payer).acquiredPrincipal = ThirdPartyConsistency.acquired d.cash.basis
    (d.before.debts d.cash.tender.contract).principal (y .payer).sellerPrincipal ∧
  (y .loss).1.net = d.file.conduct.net ∧
  (D).interest.history.loss = LossReview.reduce (y .loss).1 (y .conduct).2 ∧
  BookLoss.consistent D d.file.limit choice (y .cap).2 ∧
  ∃ x, Witness (BookCash.model G C A Z d.days) (BookRevaluation.date G) x ∧
    x.1.sanctions.choice = choice ∧ matchesTill d y x ∧
    BookCash.title G C A Z x.2 ∧
    x.1.usePayment.remaining = (y .fee).result.remaining

theorem till_exact (q : BookSanctions.Case String P) (link : TillLink d q)
    (h : Block.solved t q.reading J S y) (choice : Option Nat) :
    tillLaw d y choice ↔ BookSanctions.allowed q choice := by
  rw [← till_choice d q link choice,← BookCash.extend G C A Z d.days link.checked.accepted]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,x,w,pick,_⟩
    exact ⟨x,w,pick⟩
  rintro ⟨x,w,pick⟩
  have ok := link.checked
  have wire := first_wire d t _ y ok h
  have matched := cash_read d t _ y ok h x w
  have laws := BookCash.laws G C A Z d.days x w
  have loss := laws (.civil .loss (by intro bad; cases bad))
  have cap := (laws (.civil .limit (by intro bad; cases bad))).2
  obtain ⟨_,_,_,z,run,_,paid,_⟩ := wire
  obtain ⟨_,_,_,z',run',remaining⟩ := laws (.civil .usePayment (by intro bad; cases bad))
  rw [run] at run'
  cases run'
  obtain ⟨⟨credit,balance,_,_,seller,acquired⟩,title⟩ := laws .rights
  obtain ⟨early,proof⟩ := BookCash.refusal G C A Z d.days d.refusal ok.accepted ok.early
  have same := Block.cell_unique t q.reading J S (till_valid d t _ ok)
  have ep : y .early = early := same .early (h .early) proof.1
  refine ⟨first_wire d t _ y ok h,ep.symm ▸ proof,?_,?_,?_,?_,?_,?_,?_,x,w,pick,matched,title,remaining.symm.trans paid.symm⟩
  all_goals obtain ⟨_,recv,payer,_,initial,conduct,limit⟩ := matched
  · rw [recv]; exact credit
  · rw [recv]; exact balance
  · rw [payer,recv,balance]; exact seller
  · rw [payer,seller]; exact acquired
  · rw [initial]; exact loss.2.2.1
  · rw [initial,conduct]; exact loss.2.2.2.1
  · rw [limit,← pick]; exact cap

end Obligations.Audit.BookFill
