import Audit.BookDiagnosisPositiveTests
import Audit.BookDiagnosisSample105
import Audit.BookDischargeParts
namespace Obligations.Audit.BookDiagnosis.Filing
open BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
open SuretyConsistency (FilingBounds)
open BookCoherence (World answers atHistory)
open BookEffective (patch read_patch suit_patch other_patch)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
  (terms : Terms) (r : Profile) (s : Supply Id Party V missing)
local notation "D" => rest terms s
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D
local notation "F" => BookColumns.book R W
local notation "P" => BookColumns.plan R W
local notation "U" => index R (paragraph Tag.suit,())
local notation "Mark" => BookBasis.docketMark (X := X) out cut day amount
local notation "Scope" => @BookChronology.histories Id Party cut day
local notation "Hist" => Lawsuits Id Party
local notation "At" => stamp cut day
local notation "Read" => BookCoupled.read p out a b other cut day amount terms r s
local notation "Sig" => fun xs : Hist => Assessment.history (docket out cut day amount xs)
local notation "Worlds" => World R P (Option FilingBounds)
local notation "Sol" => BookDiagnosis.possible R P (Mark) Scope r
local notation "Try" => trial R P (Mark) Scope
local notation "Old" => fixedSheet (T := Option FilingBounds) R W
local notation "New" => patch p out a b other cut day amount terms r s
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable (xs ys : Lawsuits Id Party) (g : Group)

open Surety (PrincipalParts Imputation)
open BookDischarge (reduce total)
variable (parts : PrincipalParts) (payments : List Nat) (order : Imputation)

def retained (filed : Nat) := min filed (match order with
  | .unsecuredFirst => min parts.secured (parts.secured + parts.unsecured - total payments)
  | .securedFirstByAgreement => parts.secured - total payments)

theorem calculated (filed : Nat) :
    min (reduce parts order payments).secured filed = retained parts payments order filed := by
  cases order with
  | unsecuredFirst => exact BookDischarge.liquidation parts payments filed
  | securedFirstByAgreement =>
    rw [BookDischarge.history]
    simp only [Surety.PrincipalParts.apply,retained]
    omega

theorem changes (filed : Nat) :
    retained parts payments .securedFirstByAgreement filed <
      retained parts payments .unsecuredFirst filed ↔
      0 < parts.secured ∧ 0 < parts.unsecured ∧ 0 < total payments ∧
      total payments < parts.secured + parts.unsecured ∧ parts.secured - total payments < filed := by
  simp only [retained]
  omega

theorem partial105 (ord : b ≤ a) (stat : staticRows s)
    (linked : amount = (reduce parts order payments).secured) (n : Nat) :
    realizes p out a b other cut day amount terms r s ys ParagraphReview.paragraphs n ↔
      BookGround.certified R P (Mark) r Scope ∧
      retained parts payments order (summaryOf out cut day ys).2.1 ≤ n ∧
      n ≤ retained parts payments order
        ((summaryOf out cut day ys).2.2 + (summaryOf out cut day ys).1) := by
  rw [exactRange p out a b other cut day amount terms r s [] ys ParagraphReview.paragraphs ord stat
    (ParagraphReview.covers _) n,certificate105 _ _ _ _ _ _ _ _ _ _ _ _ ord stat]
  simp only [lo,hi,← calculated,← linked]

def afterCredit (paid filed : Nat) :=
  retained parts payments order (filed + paid) - paid

theorem net (paid filed : Nat) :
    min ((reduce parts order payments).secured - paid) filed =
      afterCredit parts payments order paid filed := by
  rw [afterCredit,← calculated]
  omega

theorem posted105 (ord : b ≤ a) (stat : staticRows s)
    (linked : amount = (reduce parts p.imputation payments).secured - out.creditedFromSurety)
    (n : Nat) :
    realizes p out a b other cut day amount terms r s ys ParagraphReview.paragraphs n ↔
      BookGround.certified R P (Mark) r Scope ∧
      afterCredit parts payments p.imputation out.creditedFromSurety (summaryOf out cut day ys).2.1 ≤ n ∧
      n ≤ afterCredit parts payments p.imputation out.creditedFromSurety
        ((summaryOf out cut day ys).2.2 + (summaryOf out cut day ys).1) := by
  rw [exactRange p out a b other cut day amount terms r s [] ys ParagraphReview.paragraphs ord stat
    (ParagraphReview.covers _) n,certificate105 _ _ _ _ _ _ _ _ _ _ _ _ ord stat]
  simp only [lo,hi,← net,← linked]

open BookFill.ChargeTests BookSanctionTests
theorem instance500 :
    limited.post = .ok cappedOut ∧
    500 = (reduce ⟨1500,600⟩ limited.imputation [limited.debtorPayment.amount]).secured -
      (receive cappedOut 5 partialSale).creditedFromSurety ∧
    afterCredit ⟨1500,600⟩ [limited.debtorPayment.amount] limited.imputation
      (receive cappedOut 5 partialSale).creditedFromSurety 700 = 500 ∧
    afterCredit ⟨1500,600⟩ [limited.debtorPayment.amount] .securedFirstByAgreement
      (receive cappedOut 5 partialSale).creditedFromSurety 700 = 400 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

open PersonalLiquidationConsistency (Sequence)
theorem actual105 (t : BookSanctions.Terms String String)
    (part objected intact yes : Bool) (seq : Sequence) (x : Option Nat) (gap : Option Int)
    (zs : Lawsuits String String) (n : Nat) :
    let state := summaryOf (receive cappedOut 5 partialSale) endDate 8 zs
    let keep := afterCredit ⟨1500,600⟩ [limited.debtorPayment.amount] limited.imputation
      (receive cappedOut 5 partialSale).creditedFromSurety
    Positive.can t part objected intact yes seq x gap zs n ↔
      BookGround.audit105 t part objected intact yes seq x gap ∧
      keep state.2.1 ≤ n ∧ n ≤ keep (state.2.2 + state.1) := by
  dsimp only
  rw [Positive.range t part objected intact yes seq x gap [] zs n,Positive.reduced]
  simp only [lo,hi,← net,← instance500.2.1]

end Obligations.Audit.BookDiagnosis.Filing
