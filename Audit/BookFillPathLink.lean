import Audit.BookFillPathRead
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open ClaimTransfer DebtAssumption
variable {P : Type} [DecidableEq P]
variable (path : DebtPath P) (price : BookDeposit.Ledger P) (j : BookCash.Attempt String P)
local notation "U" => path.change
local notation "E" => path.estate
local notation "B" => path.running
local notation "D" => path.decision
variable (t : BookReadings.Terms) (r : Profile)
local notation "J" => pathBlock P
local notation "I" => pathRows path price j

structure Review (P : Type) where
  receipt : String
  firstPrice : Nat
  rivalPrice : Nat
  findings : List (Priority.DebtorFinding String P)

variable (p : Surety.ConsecutivePayments String P) (d : Surety.Distribution) (m : Resale String P)
  (onDay : Nat) (cut : Moment) (g : DealFacts String P) (review : Review P)

def reviewed := (portionRace p d m onDay cut g review.receipt review.firstPrice review.rivalPrice).positionAt
  cut cut review.findings

def pathLink :=
  cut = path.opening ∧ path.id = p.opening.loan.id ∧ path.debtor = p.opening.loan.debtor ∧
  path.holder = m.buyer ∧
  (U).journal.all (fun e => e.id != g.receipt && e.id != review.receipt) = true ∧
  ((E).payments ++ (E).other).all (fun e => e.id != g.receipt && e.id != review.receipt) = true ∧
  ∃ pos, reviewed p d m onDay cut g review = .ok (some pos) ∧
    pos.right = path.id ∧ pos.debtor = path.debtor ∧ pos.holder = some path.holder ∧
    pos.assigned = path.amount ∧ pos.assigned + pos.discharged = (assignedValue d m).holderLeft

theorem path_balance (ok : PathOK path) (linked : pathLink path p d m onDay cut g review) :
    ∃ pos, reviewed p d m onDay cut g review = .ok (some pos) ∧
      pos.discharged + (B).credited.foldr (fun row total => row.2 + total) 0 +
        (estateInput path).ledger.debt.claim.quantity = (assignedValue d m).holderLeft := by
  obtain ⟨_,_,_,_,_,_,pos,read,_,_,_,amount,balanced⟩ := linked
  have accounted : AssumedCreditJournal.accounted B :=
    AssumedCreditJournal.atTime_accounted (pathFile path) _ _ _ _ ok.posted
  refine ⟨pos,read,?_⟩
  change pos.discharged + (B).credited.foldr (fun row total => row.2 + total) 0 +
    (B).account.remaining = _
  unfold AssumedCreditJournal.accounted at accounted
  omega

def pathApart (P : Type) [DecidableEq P] : Split (securityBlock P) (pathBlock P) :=
  ⟨by rintro (i|i) j <;> cases i <;> cases j <;> exact fun h => by cases h⟩

def successionBlock (P : Type) [DecidableEq P] :=
  combine (securityBlock P) (pathBlock P) (pathApart P)

end Obligations.Audit.BookFill
