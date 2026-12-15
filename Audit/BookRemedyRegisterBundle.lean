import Audit.BookRemedyRegisterRows
namespace Obligations.Audit.BookRemedyRegister
open BookFill BookFill.ChargeTests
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

local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited

def splitWork : Split J sectionBlock := ⟨(workApart groupCase).apart⟩
def withChoices := combine J sectionBlock splitWork
def splitTrade : Split withChoices (exchangeBlock String) := ⟨(exchangeApart groupCase).apart⟩
def withTrade := combine withChoices (exchangeBlock String) splitTrade
def splitCash : Split withTrade (tillBlock counter) := ⟨(tillApart groupCase counter).apart⟩
def bundle := combine withTrade (tillBlock counter) splitCash
theorem lastGroup : LastGroup bundle :=
  ⟨(till_last groupCase counter).inside,(till_last groupCase counter).covers⟩

variable (ns : Mail)
def rows := combineSource withTrade (tillBlock counter) splitCash
  (combineSource withChoices (exchangeBlock String) splitTrade
    (combineSource J sectionBlock splitWork Y (source ns)) (exchangeSource returned))
  (tillSource counter)

theorem valid : bundle.valid T sarbash (rows ns) := by
  obtain ⟨guaranteed,_⟩ := guarantee_read (L over) "кандидат" rates award2 snd2.review P
    T sarbash check2 rfl rfl
  have good : Block.valid T sarbash G H :=
    (combined_valid ..).mpr ⟨guaranteed,price_valid (L over) invoice true 50 T sarbash invoice_link⟩
  have next : Block.valid T sarbash M N := (combined_valid ..).mpr
    ⟨good,path_legal continued invoice j T sarbash path_ok attempt_ok⟩
  have prior : Block.valid T sarbash J Y := (combined_valid ..).mpr ⟨next,group_valid groupCase T sarbash⟩
  exact (combined_valid ..).mpr ⟨(combined_valid ..).mpr ⟨(combined_valid ..).mpr
    ⟨prior,legal ns T sarbash⟩,exchange_valid returned T sarbash⟩,
    till_valid counter T sarbash counter_link.checked⟩

def view (ans : bundle.values) : sectionBlock.values := fun i => ans (.inl (.inl (.inr i)))

theorem solved (ans : bundle.values) (h : bundle.solved T sarbash (rows ns) ans) :
    sectionBlock.solved T sarbash (source ns) (view ans) :=
  fun i => h (.inl (.inl (.inr i)))

end Obligations.Audit.BookRemedyRegister
