import Audit.BookAuthorArchiveFields
import Audit.BookAuthorArchiveUnified
namespace Obligations.Audit.BookAuthorArchive
open BookFill BookFill.ChargeTests BookCoercion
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
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 d) both cash (withIV limited 1500 endDate d provedIV S))))))
local notation "D" => rest (BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited) Cells
local notation "R" => refsAt (location limited endDate day D)
local notation "W" => whole limited (receive cappedOut 5 d) 1500 1500 other endDate day amount D
variable (sale : Realized limited Q ⟨none,.prohibited⟩ cappedOut endDate day amount both cash 5 d)
  (deal : ResaleOK limited d provedIV 5 endDate) (valid : TitleOK limited d provedIV endDate enteredIV acct)
  (docOK : sameDocument limited d provedIV endDate enteredIV) (bank : 0 ≤ delta ∧ delta ≤ 30)


local notation "Terms₀" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "Output" => Full (Block.fields K String String (FinalValue F))
set_option quotPrecheck false
local notation "View" => fun o : Output => fun i : WorkKey => Block.read K o (.inl (.inl (.inr i)))

def demands {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
    (out : PostedPayments Id Party) (cut : Moment) (day amount : Nat)
    (q : Lawsuits Id Party → Nat → Prop) :=
  let f := fun xs => (docket out cut day amount xs).history
  (∀ xs n, q xs n → BookEffective.legal (f xs) n) ∧
    ∀ xs n ys m, q xs n → q ys m → f xs = f ys → n = m

def fee : Reading → Nat
  | .author => 0
  | .hypotheticalOrder => 9

def checked (court : Nat) (q : Lawsuits String String → Nat → Prop) :=
  unified limited (receive cappedOut 5 d) 1500 1500 other endDate day amount Terms₀ sarbash Cells q (fun o =>
    coherent mode part objected intact yes seq delta o ∧ (View) o .court = court)

theorem exact105 (hs : Realized limited Q ⟨none,.prohibited⟩ cappedOut endDate day amount both cash 5 d)
    (hd : ResaleOK limited d provedIV 5 endDate) (hv : TitleOK limited d provedIV endDate enteredIV acct)
    (hm : sameDocument limited d provedIV endDate enteredIV)
    (court : Nat) (q : Lawsuits String String → Nat → Prop) :
    checked mode part objected intact yes seq delta other day amount cash d acct court q ↔
      (0 ≤ delta ∧ delta ≤ 30) ∧ court = fee mode ∧ demands (receive cappedOut 5 d) endDate day amount q := by
  have fixed : staticRows Cells := all_static limited Q 1500 other c cappedOut endDate (some 16) 40 staff (evidence true)
    none ordinary both cash 5 d provedIV enteredIV acct BookBankGap.actual (some delta)
    K C F (till_last groupCase counter)
  have law := BookEffective.criterion limited (receive cappedOut 5 d) 1500 1500 other endDate day amount Terms₀ sarbash Cells fixed q
  have amountOK (o : Output) (h : coherent mode part objected intact yes seq delta o) :
      (View) o .court = fee mode := by
    have eq := h.2.2.2.1.1
    exact eq.trans (by cases mode <;> rfl)
  constructor
  · rintro ⟨v,w,h,t,result⟩
    obtain ⟨validFields,eq⟩ := result []
    obtain ⟨a,b,fits,_⟩ := (BookBankGap.range_exact ..).mp validFields.1
    have allowed := (BookBankGap.actual_range delta).mp
      ((BookBankGap.works_exact ..).mpr ⟨a,b,fits⟩)
    exact ⟨allowed,eq.symm.trans (amountOK _ validFields),(law.mp ⟨v,w,h,t⟩).2⟩
  rintro ⟨hb,rfl,requirements⟩
  have good := consistent mode part objected intact yes seq delta other day amount cash d acct hs hd hv hm hb
  have base := (BookBasis.oneFile limited (receive cappedOut 5 d) 1500 1500 other endDate day amount Terms₀ sarbash Cells rfl rfl limited_run.2.1
    limited_run.2.2.1 (by decide) hs.dueNow fixed []).mpr
    ((BookBasis.anchor105 limited (receive cappedOut 5 d) 1500 1500 other endDate day amount Terms₀ sarbash Cells (by decide) fixed []).mp good)
  unfold checked
  refine (strengthen limited (receive cappedOut 5 d) 1500 1500 other endDate day amount Terms₀ sarbash Cells q _ ?_).mpr (law.mpr ⟨base,requirements⟩)
  intro xs o h
  have ok := workFields mode part objected intact yes seq delta other cash d acct xs o h
  exact ⟨ok,amountOK o ok⟩

end Obligations.Audit.BookAuthorArchive
