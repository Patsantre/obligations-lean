import Audit.BookIdentityJoint
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
local notation "Q" => ctx policy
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
local notation "K" => tillBundle groupCase counter
local notation "C" => combineSource E (tillBlock counter) (tillApart groupCase counter) O (tillSource counter)

open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "F" => finish part objected intact yes seq
local notation "T" => Block.add K C (closeRows F K (till_last groupCase counter))
variable (delta : Int)
local notation "A" => withBank BookBankGap.actual (some delta) T

variable (other day amount cash : Nat) (d : Distribution) (acct : Collection String String d)
local notation "S" => withTitle limited d provedIV 5 endDate enteredIV acct A
local notation "Cells" => (plus limited 1500 other c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 d) both cash (withIV limited 1500 endDate d provedIV S))))))
local notation "D" => rest (BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited) Cells
local notation "R" => refsAt (location limited endDate day D)
local notation "W" => whole limited (receive cappedOut 5 d) 1500 1500 other endDate day amount D
variable (sale : Realized limited Q ⟨none,.prohibited⟩ cappedOut endDate day amount both cash 5 d)
  (deal : ResaleOK limited d provedIV 5 endDate) (valid : TitleOK limited d provedIV endDate enteredIV acct)
  (docOK : sameDocument limited d provedIV endDate enteredIV) (bank : 0 ≤ delta ∧ delta ≤ 30)

noncomputable def identityCase : Identity.Case String String sarbash where
  X := _
  V := _
  p := limited
  out := receive cappedOut 5 d
  a := 1500
  b := 1500
  other := other
  cut := endDate
  day := day
  amount := amount
  terms := ⟨none,.prohibited⟩
  rows := Cells
  debt := by rfl
  undertaking := by rfl
  before := limited_run.2.1
  after := limited_run.2.2.1
  ord := by decide
  now := sale.dueNow
  fixed := all_static limited Q 1500 other c cappedOut endDate (some 16) 40 staff (evidence true)
    none ordinary both cash 5 d provedIV enteredIV acct BookBankGap.actual (some delta)
    K C F (till_last groupCase counter)
  good := portfolio_good part objected intact yes seq delta other day amount cash d acct sale deal valid docOK bank

noncomputable def casePair : Bool → Identity.Case String String sarbash
  | false => identityCase true true true true .deathFirst 0 100 8 500 300 partialSale accountMinor
      minor resaleMinor registeredMinor (by rfl) (by decide)
  | true => identityCase false false false false .liquidationFirst 30 200 9 300 700 majorSale accountMajor
      laterSale resaleMajor registeredMajor (by rfl) (by decide)

end Obligations.Audit.BookFill.ChargeTests

