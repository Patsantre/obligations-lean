import Audit.BookIdentityReport
import Audit.BookIdentityTests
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

open IndependentGuarantee.BeneficiaryLiability (Shares)
open Identity (planOf reported)
local notation "File" => identityCase part objected intact yes seq delta other day amount cash d acct sale deal valid docOK bank

open Paragraphs
private theorem skipAdded {Id Party X : Type} {V : X → Type} {need : Paragraph → Prop}
    (k : Paragraph) (i : Item Id Party V k) (s : Supply Id Party V (exceptFor need k))
    (q : Paragraph) (h : need q) (e : q ≠ k) : add k i s q h = s q ⟨h,e⟩ := by
  simp only [add,dif_neg e]

private theorem skipGroup {Id Party X B : Type} {V : X → Type} {need : Paragraph → Prop}
    (root : B → Paragraph) (items : ∀ k, Item Id Party V (root k))
    (s : Supply Id Party V (outside need root)) (q : Paragraph) (h : need q)
    (e : ¬ ∃ k, root k = q) : insertGroup root items s q h = s q ⟨h,e⟩ := by
  simp only [insertGroup,dif_neg e]

theorem bank_selected (i : Bool) (hm : missing (bankRoot i)) :
    Cells (bankRoot i) hm =
      bankItem BookBankGap.actual (some delta) (Block.extend K (FinalValue F)) i := by
  have h := bankNeed i
  unfold plus withCharges withOffset withActor withBond withIV withTitle
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.1.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.2) ?_
  refine Eq.trans (skipGroup _ _ _ _ _ h.2) ?_
  unfold withBank
  rw [inserted _ _ _ bankDistinct]

end Obligations.Audit.BookFill.ChargeTests
