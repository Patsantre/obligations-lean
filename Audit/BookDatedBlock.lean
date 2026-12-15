import Audit.BookDatedCertificate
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

theorem legal (routeOK : PathOK route) : Block.valid TT sarbash K C := by
  have h := (guarantee_read (L over) "кандидат" rates award2 snd2.review P TT sarbash check2 rfl rfl).1
  have j₁ : Block.valid TT sarbash G H :=
    (combined_valid ..).mpr ⟨h,price_valid _ _ _ _ _ _ invoice_link⟩
  have j₂ : Block.valid TT sarbash M N :=
    (combined_valid ..).mpr ⟨j₁,path_legal _ _ _ _ _ routeOK attempt_ok⟩
  have j₃ : Block.valid TT sarbash J Y :=
    (combined_valid ..).mpr ⟨j₂,group_valid groupCase TT sarbash⟩
  have j₄ : Block.valid TT sarbash Z U :=
    (combined_valid ..).mpr ⟨j₃,work_valid _ _ _ repairOK⟩
  have j₅ : Block.valid TT sarbash E O :=
    (combined_valid ..).mpr ⟨j₄,exchange_valid returned TT sarbash⟩
  exact (combined_valid ..).mpr ⟨j₅,till_valid _ _ _
    (counter_open policy (.inr (.inr rfl)) checked).checked⟩

end Obligations.Audit.BookEarlySale
