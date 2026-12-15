import Audit.BookCashSaleCheck
import Audit.AssignmentRiskConsistency

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {K P I B L Q R : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency
variable (a z : Position) (days : Series)
open FundedSeries FundedSearch ThirdPartyCalendar
open ClaimTransfer.Bargain NoticeDiagnosis
open ReceiptCalendar (Demand)
variable {D : Type} [DecidableEq D] (r : Register D K P)
variable (ev : List (Attribution K P)) (qs : List (Observation P)) (ds : List Demand)
open ClaimTransfer
open ClaimTransfer.Formality
variable (c : Sale K P)
open ClaimTransfer.Priority

structure Bid (K P : Type) where
  id : K
  buyer : P
  agreed : Moment
  notBefore : Moment
  price : Nat

structure Contest (K P : Type) where
  price : Nat
  rivals : List (Bid K P)
  rows : List (ClaimTransfer.Entry K (Posting K P Unit))
  facts : List (Priority.Knowledge K P)
  decisions : List (DebtorFinding K P)
  complete : Moment

variable (x : Contest K P)

def firstBid : Bid K P := ⟨c.id,c.buyer,c.facts.agreed,c.notBefore,x.price⟩

/-- Отдельный счёт только приобретённой доли с даты её получения.
Квалификация будущего приобретения сохраняется в исходном деле. -/
def portion : Future.Right K P Unit :=
  let v := (futureCase g p a r c r.through).history.right
  {v with arose := v.available,acquiredUnder := none}

def records : Future.History K P Unit :=
  {register := {completeThrough := r.through},payments := x.rows,
   notices := NoticeCopies.letters r.copies,proofs := r.proofs}

def bidBook (b : Bid K P) : Bargain.Book K P Unit :=
  let right := portion g p a r c
  let con : Bargain.Contract K P Unit :=
    {id := b.id,version := b.id,document := b.id,assignor := p.payer,assignee := b.buyer,
     description := {selection := .each,contract := some right.claim.id},
     basis := .sale () (.fixed b.price),closing := .underContract (.notBefore b.notBefore)}
  let declarations := [Bargain.Declaration.mk b.id b.id b.id .contract p.payer b.buyer b.agreed,
    ⟨b.id,b.id,b.id,.contract,b.buyer,p.payer,b.agreed⟩]
  {contract := con, facts := {completeThrough := r.through,declarations},
   rights := [right],history := records r x,
   limits := fun _ => {terms := {contractualRestriction := c.ban},
                       covenant := if c.ban then .prohibition else .none}}

def race : Race K P Unit :=
  ⟨portion g p a r c,records r x,
    (firstBid c x :: x.rivals).map (bidBook g p a r c x)⟩

def winner : Grant K P :=
  ⟨c.id,c.buyer,saleTime g p a r c,(soldClaim g p a r).quantity⟩

def competition (t : Moment) := (race g p a r c x).atTime t r.through

def leads (w : Grant K P) (others : List (Grant K P)) :=
  0 < w.units ∧ ∀ b ∈ others, b.deal ≠ w.deal ∧ w.time.before b.time = true ∧ b.units = 0

def earliest (w : Grant K P) (others : List (Grant K P)) :=
  decide (0 < w.units) && others.all (fun b =>
    decide (b.deal ≠ w.deal) && w.time.before b.time && decide (b.units = 0))

theorem earliest_iff (w : Grant K P) (others : List (Grant K P)) :
    earliest w others = true ↔ leads w others := by
  simp [earliest,leads,List.all_eq_true,and_assoc]

theorem unique (w : Grant K P) (others : List (Grant K P)) (h : leads w others)
    (b : Grant K P) (mem : b ∈ w::others) :
    (0 < b.units ↔ b = w) ∧ (b ≠ w → b.units = 0 ∧ w.time.before b.time = true) := by
  rcases List.mem_cons.mp mem with rfl|m
  · simp [h.1]
  obtain ⟨different,time,zero⟩ := h.2 b m
  have ne : b ≠ w := fun eq => different (congrArg Grant.deal eq)
  simp [ne,zero,time]

end Obligations.Audit.BookCash
