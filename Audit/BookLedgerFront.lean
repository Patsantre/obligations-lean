import Audit.BookLedgerLaw
namespace Obligations.Audit.BookLedger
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
local notation "Z" => workBundle groupCase
variable (mode : BookCoercion.Reading)
local notation "U" => combineSource J (workBlock String) (workApart groupCase) Y (workSource (BookCoercion.job mode))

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
local notation "S" => withTitle limited splitSale provedIV 5 endDate enteredIV paidIV A
local notation "Supply₀" => (plus limited 1500 100 c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 splitSale) both 1200 (withIV limited 1500 endDate splitSale provedIV S))))))

local notation "terms₀" => (BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited)
local notation "D" => rest terms₀ Supply₀
local notation "R" => refsAt (location limited endDate 8 D)
local notation "W" => whole limited (receive cappedOut 5 splitSale) 1500 1500 100 endDate 8 0 D
local notation "O₀" => Full (Block.fields K String String (FinalValue F))
local notation "bk" => BookColumns.book R W
variable (xs : Lawsuits String String)

open Composition ParagraphSources
def front (o : O₀) :=
  (∃ n, read o = record limited 1500 1500 100 n) ∧
  Witness PartialPerformanceConsistency.partialOffer (offer limited 1500 c) (o (.inr none)) ∧
  awards o false = some (Q).terms.court.accrued.amount ∧
  awards o true = some 16 ∧
  Witness (DefaultInterestConsistency.model String String) (Q).interest (claimsAt o) ∧
  BookFill.accepted Q (some 16) (resultAt o) ∧
  episodeAt o = episodeKey Q ∧ recordedSale o = some splitSale ∧
  recordedIV o = ledgerIV limited 1500 splitSale provedIV endDate ∧
  titleAt o = titleLedger limited splitSale provedIV 5 endDate enteredIV paidIV

theorem firstRows (o : O₀) (ok : accepted mode part objected intact yes seq delta xs o) :
    front part objected intact yes seq o := by
  obtain ⟨core,extra⟩ := (whole_exact limited (receive cappedOut 5 splitSale) 1500 1500 100 endDate
    8 0 D xs sarbash o).mp ok
  obtain ⟨_,n,_,e⟩ := (exact_result _ _ _ _ _ _ _ _ _ _ (Nat.le_refl 1500) _).mp core
  have h := (fits_iff limited (receive cappedOut 5 splitSale) 1500 1500 100 endDate 8 0
    terms₀ xs sarbash Supply₀ o).mp extra
  obtain ⟨part₀,left⟩ := (fit_plus limited 1500 100 c terms₀ xs sarbash o 1500 n _ e).mp h
  obtain ⟨_,⟨base,legal,interest₀⟩,left⟩ := (with_fit limited Q terms₀ xs o _ checked).mp left
  unfold withOffset at left
  obtain ⟨off,left⟩ := (add_fits offsetRoot _ _ terms₀ xs sarbash wantOffset (leader_root offsetRoot) o).mp left
  obtain ⟨amount,settled⟩ := (exact_offset Q terms₀ xs (some 16) 40 o checked).mp ⟨legal,off⟩
  obtain ⟨⟨_,persons⟩,left⟩ := (actor_all_fit Q terms₀ xs staff (evidence true) none o _
    (fault_valid true)).mp left
  unfold withBond at left
  obtain ⟨iv,title⟩ := (iv_all_fit limited Q terms₀ xs 1500 endDate splitSale provedIV S o).mp
    (tailOne (tailOne left))
  obtain ⟨_,_,sale,entries⟩ := (iv_fit limited terms₀ xs 1500 splitSale provedIV 5 endDate sarbash o
    proved_ok (by rw [limited_run.2.2.2.2.2.1]; decide)).mp iv
  have reg := (title_all_fit limited terms₀ xs splitSale provedIV 5 endDate sarbash enteredIV paidIV o
    A proved_ok registeredIV (congrFun entries .assignment)).mp title
  exact ⟨⟨n,e⟩,part₀,base,amount,interest₀,settled,persons,sale,entries,reg.1.2⟩

end Obligations.Audit.BookLedger
