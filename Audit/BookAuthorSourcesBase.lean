import Audit.BookSharedSourcesComplete
import Audit.BookAuthorArchiveRun
import Audit.BookCoercionTogether
namespace Obligations.Audit.BookAuthorSources
open BookSharedSources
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
variable (mode : BookCoercion.Reading) (v : Variant)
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
local notation "U" => combineSource J (workBlock String) (workApart groupCase) Y (workSource (BookCoercion.job mode))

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


theorem rows : staticRows Items :=

  all_static limited Q 1500 100 c cappedOut endDate x 40 staff (evidence true) none
    ordinary both 300 5 partialSale provedIV enteredIV accountMinor BookBankGap.actual gap
    K C F (till_last groupCase (atCounter t))


theorem certificate : (offsetOK v x && bankOK gap) = true ↔
    BookGround.certified R PlanD TagD sarbash ScopeD := by
  have kind : t = pending ∨ t = tiny ∨ t = policy := by
    cases v <;> simp [termsOf]
  have ok : BookSanctions.valid Q := by
    cases v
    · exact checked
    · exact BookSanctionTests.before
    · exact tiny_ok
  rw [accept part objected intact yes seq, BookGround.audit_exact,
    scenario_exact _ _ _ _ _ _ _ _ kind ok]
  apply Iff.symm
  have sale : Realized limited Q ⟨none,.prohibited⟩ cappedOut endDate 8 500 both 300 5 partialSale :=
    ⟨minor.valid,minor.afterInterest,minor.booked,minor.ended,minor.start,minor.atReceipt,minor.split,minor.dueNow⟩
  exact BookGround.check_verified105 limited Q ⟨none,.prohibited⟩ 1500 100 c 1500 cappedOut endDate 8 500 x 40
    staff (evidence true) none ordinary both 300 5 partialSale provedIV enteredIV accountMinor
    (L over) "кандидат" rates award2 snd2.review P 50 none (by decide) (by intro _ h; contradiction)
    gap invoice true 50 continued j groupCase (BookCoercion.job mode) returned (atCounter t) F
    ok limited_run.1 limited_run.2.1 limited_run.2.2.1 (by decide) (by rw [limited_run.2.2.2.2.2.1]; decide) limited_run.2.2.2.2.1 (fault_valid true) staff_link
    (by rfl) sale staff_valid (by unfold balancedBefore; decide) resaleMinor registeredMinor
    (finish_ok part objected intact yes seq) check2 rfl rfl (counter_open t kind ok) (BookCoercion.valid mode) invoice_link path_ok attempt_ok


end Obligations.Audit.BookAuthorSources
