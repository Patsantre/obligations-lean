import Audit.BookSharedSourcesConflict
namespace Obligations.Audit.BookSharedSources
open BookDiagnosis BookDiagnosis.Positive
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
open ParagraphSources
open PerformanceInKind BookFill BookFill.ChargeTests BookReadings
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
open Origin
variable (v : Variant)
local notation "t" => termsOf v
local notation "Q" => ctx t
local notation "G" => securityBlock String
local notation "P" => snd2.suspension.get (by rfl)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

local notation "H" => combineSource (guarantee String) (priceBlock String) (distinctPrice String)
  (guaranteeSource (L over) "кандидат" snd2.review P) (priceSource invoice true 50)

open BookCashContractTests (j)
local notation "M" => successionBlock String
local notation "N" => combineSource G (pathBlock String) (pathApart String) H (pathRows continued invoice j)
local notation "J" => pluralBlock groupCase
local notation "Y" => combineSource M (groupBlock groupCase) (groupApart groupCase) N (groupSource groupCase)
local notation "Z" => workBundle groupCase
local notation "U" => combineSource J (workBlock String) (workApart groupCase) Y (workSource repair)

local notation "E" => exchangeBundle groupCase
local notation "O" => combineSource Z (exchangeBlock String) (exchangeApart groupCase) U (exchangeSource returned)
local notation "K" => tillBundle groupCase (atCounter t)
local notation "C" => combineSource E (tillBlock (atCounter t)) (tillApart groupCase (atCounter t)) O (tillSource (atCounter t))

open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "F" => finish part objected intact yes seq
local notation "T" => Block.add K C (closeRows F K (till_last groupCase (atCounter t)))
variable (x : Option Nat) (gap : Option Int)
local notation "A" => withBank BookBankGap.actual gap T
local notation "S" => withTitle limited partialSale provedIV 5 endDate enteredIV accountMinor A
local notation "Items" => (plus limited 1500 100 c (withCharges limited Q
  (withOffset Q x 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 partialSale) both 300 (withIV limited 1500 endDate partialSale provedIV S))))))
local notation "TermsD" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "D" => rest TermsD Items
local notation "R" => refsAt (location limited endDate 8 D)
local notation "W" => whole limited (receive cappedOut 5 partialSale) 1500 1500 100 endDate 8 500 D



local notation "PlanD" => BookColumns.plan R W
local notation "TagD" => BookFill.Documents.docketKey cappedOut endDate 8 500 5 partialSale
local notation "ScopeD" => BookChronology.histories endDate 8

set_option maxHeartbeats 9000000
local notation "OutD" => receive cappedOut 5 partialSale


local notation "Hist" => BookChronology.Lawsuits String String

variable {Key : Type} [DecidableEq Key]
variable (rs : List (Row (BookChronology.Lawsuits String String) Key)) (m : Mode)

def filing := signature OutD endDate 8 500

def outcome :=
  if !agrees (background rs) then 0
  else if !(offsetOK v x && bankOK gap) then 1
  else if check rs m filing then 3 else 2

local notation "Sheets" => BookSourceOrders.sheet (termsOf v) part objected intact yes seq x gap

theorem screen : outcome v x gap rs m = 3 ↔
    agrees (background rs) = true ∧ (offsetOK v x && bankOK gap) = true ∧
    check rs m filing = true := by
  unfold outcome
  cases agrees (background rs) <;> cases (offsetOK v x && bankOK gap) <;>
    cases check rs m filing <;> decide

theorem executable105 : outcome v x gap rs m = 3 ↔ supported rs m Sheets := by
  rw [screen,optimized,accept part objected intact yes seq]
  exact (joint105 limited OutD 1500 1500 100 endDate 8 500 TermsD sarbash Items rs m
    (by decide) (Positive.stable (termsOf v) part objected intact yes seq x gap)).symm

theorem after105 : outcome v x gap rs .after = 3 ↔ (∃ f, valid rs f) ∧
    ∀ f, valid rs f → ∃ read, Sheets read ∧ stable rs read f := by
  rw [executable105 v part objected intact yes seq,later]

theorem before105 : outcome v x gap rs .before = 3 ↔ (∃ f, valid rs f) ∧
    ∃ read, Sheets read ∧ ∀ f, valid rs f → stable rs read f := by
  rw [executable105 v part objected intact yes seq,earlier]

theorem conflict105 (h : outcome v x gap rs m = 2) :
    ∃ a ∈ rs, ∃ b ∈ rs, ¬ supported [a,b] m Sheets := by
  have no : check rs m filing = false := by
    unfold outcome at h
    split at h
    · cases h
    split at h
    · cases h
    cases e : check rs m filing <;> simp_all
  obtain ⟨a,i,b,j,_,bad⟩ := twoRows _ _ _ no
  refine ⟨a,i,b,j,?_⟩
  rw [← executable105,screen,bad]
  simp

end Obligations.Audit.BookSharedSources
