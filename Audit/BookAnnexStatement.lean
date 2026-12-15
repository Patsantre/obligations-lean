import Audit.BookAnnexJoin
namespace Obligations.Audit.BookAnnex
open BookAuthorArchive BookFill BookFill.ChargeTests BookCoercion
variable (mode : Reading)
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
local notation "U" => combineSource J (workBlock String) (workApart groupCase) Y (workSource (job mode))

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
  (withOffset Q (some 16) 40 (withActor Q staff (BookFill.ChargeTests.evidence true) none
    (withBond limited ordinary (receive cappedOut 5 d) BookFill.ChargeTests.both cash (withIV limited 1500 endDate d provedIV S))))))
local notation "D" => rest (BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited) Cells
local notation "R" => refsAt (location limited endDate day D)
local notation "W" => whole limited (receive cappedOut 5 d) 1500 1500 other endDate day amount D
variable (sale : Realized limited Q ⟨none,.prohibited⟩ cappedOut endDate day amount BookFill.ChargeTests.both cash 5 d)
  (deal : ResaleOK limited d provedIV 5 endDate) (valid : TitleOK limited d provedIV endDate enteredIV acct)
  (docOK : sameDocument limited d provedIV endDate enteredIV) (bank : 0 ≤ delta ∧ delta ≤ 30)


local notation "Terms₀" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "Output" => Full (Block.fields K String String (FinalValue F))
set_option quotPrecheck false
local notation "View" => fun o : Output => fun i : WorkKey => Block.read K o (.inl (.inl (.inr i)))

open IndependentGuarantee.BeneficiaryLiability (Causation)

def linked (court : Nat) (q : BookAuthorArchive.Journal → Nat → Prop)
    (g : Ground) (x y : Nat) (ca cb : Cause) (b p : Nat) :=
  unified limited (receive cappedOut 5 d) 1500 1500 other endDate day amount Terms₀ sarbash Cells q (fun o =>
    (coherent mode part objected intact yes seq delta o ∧ (View) o .court = court) ∧
    agrees (bankAt o) g delta x y ca cb b p)

theorem link_iff (court : Nat) (q : BookAuthorArchive.Journal → Nat → Prop)
    (g : Ground) (x y : Nat) (ca cb : Cause) (b p : Nat) :
    linked mode part objected intact yes seq delta other day amount cash d acct court q g x y ca cb b p ↔
    BookAuthorArchive.checked mode part objected intact yes seq delta other day amount cash d acct court q ∧ balances g delta x y ca cb b p :=
  includeBalance limited (receive cappedOut 5 d) 1500 1500 other endDate day amount Terms₀ sarbash Cells q
    (fun o => (coherent mode part objected intact yes seq delta o ∧ (View) o .court = court)) bankAt delta g x y ca cb b p (fun _ h => h.1.1)


end Obligations.Audit.BookAnnex
