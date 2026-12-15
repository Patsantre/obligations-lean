import Audit.BookDatedCourt
import Audit.BookDatedBlock
namespace Obligations.Audit.BookEarlySale
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
open ParagraphSources
open PerformanceInKind BookFill BookFill.ChargeTests BookReadings
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
open Origin
local notation "G" => securityBlock String
local notation "P" => snd2.suspension.get (by rfl)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

local notation "H" => combineSource (guarantee String) (priceBlock String) (distinctPrice String)
  (guaranteeSource (L over) "кандидат" snd2.review P) (priceSource invoice true 50)

open BookCashContractTests (j)
local notation "M" => successionBlock String
variable (route : DebtPath String)
local notation "N" => combineSource G (pathBlock String) (pathApart String) H (pathRows route invoice j)
local notation "J" => pluralBlock groupCase
local notation "Y" => combineSource M (groupBlock groupCase) (groupApart groupCase) N (groupSource groupCase)
local notation "Z" => workBundle groupCase
local notation "U" => combineSource J (workBlock String) (workApart groupCase) Y (workSource repair)

local notation "E" => exchangeBundle groupCase
local notation "O" => combineSource Z (exchangeBlock String) (exchangeApart groupCase) U (exchangeSource returned)
local notation "K" => tillBundle groupCase (atCounter policy)
local notation "C" => combineSource E (tillBlock (atCounter policy)) (tillApart groupCase (atCounter policy)) O (tillSource (atCounter policy))

open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "F" => finish part objected intact yes seq
local notation "TT" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited

variable (e : Edit) (cash : Nat) (a : Damages.DefaultInterest.Accrued)
local notation "Q" => bill e a
local notation "D" => allocation e cash
variable (acct : BookFill.Collection String String (allocation e cash))

def completeAt := dated105 limited Q TT 1500 100 c 1500 (before e 5) endDate 8 (limit e cash)
    (some 16) 40 staff (evidence true) none ordinary (pool e) cash 5 D (court e cash)
    provedIV enteredIV acct BookBankGap.actual none K C F (till_last groupCase (atCounter policy))

def linkedAt :=
  completeAt route part objected intact yes seq e cash a acct ∧
  TillLink (atCounter policy) Q ∧
  pathLink route limited D provedIV 5 endDate enteredIV examined ∧
  ∃ z, Replay e cash a z D

theorem certifyAt (routeOK : PathOK route) (ok : verified e a) (live : cash < e.face - 100)
    (valid : TitleOK limited D provedIV endDate enteredIV acct)
    (doc : sameDocument limited D provedIV endDate enteredIV)
    (path : pathLink route limited D provedIV 5 endDate enteredIV examined) :
    linkedAt route part objected intact yes seq e cash a acct := by
  have acceptedBill := (BookEarlySale.valid e a).mpr ok
  have cap : 1500 ≤ principal limited := by rw [limited_run.2.2.2.2.2.1]; decide
  have base := BookFill.linked limited Q 1500 1500 cappedOut limited_run.1
    limited_run.2.1 limited_run.2.2.1 cap (linked e a)
  have dist := BookEarlySale.split e cash TT
  rw [(snapshot e).2] at dist
  have counter : TillLink (atCounter policy) Q :=
    ⟨(counter_open policy (.inr (.inr rfl)) checked).checked,rfl,rfl,rfl⟩
  refine ⟨?_,counter,path,(replay ..).mpr ⟨ok,rfl⟩⟩
  exact dated_certificate limited Q TT 1500 100 c 1500 (before e 5) endDate 8 (limit e cash)
    (some 16) 40 staff (evidence true) none ordinary (pool e) cash 5 D (court e cash)
    provedIV enteredIV acct BookBankGap.actual none K C F (till_last groupCase (atCounter policy))
    acceptedBill (by decide) cap base rfl rfl (fault_valid true) staff_link rfl (pre e) dist
    (credit e cash) staff_valid ((transfer e cash).mpr live) valid doc (legal route routeOK)
    (finish_ok part objected intact yes seq) ((fixed e a ok _).mpr rfl)
    ((difference_exact none).mpr trivial) rfl rfl limited_run.2.1 limited_run.2.2.1 (dueNow e cash)

abbrev linked105 := linkedAt continued

theorem certify (ok : verified e a) (live : cash < e.face - 100)
    (valid : TitleOK limited D provedIV endDate enteredIV acct)
    (doc : sameDocument limited D provedIV endDate enteredIV)
    (path : pathLink continued limited D provedIV 5 endDate enteredIV examined) :
    linked105 part objected intact yes seq e cash a acct :=
  certifyAt continued part objected intact yes seq e cash a acct path_ok ok live valid doc path

end Obligations.Audit.BookEarlySale
