import Audit.BookReplayCompact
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
open Composition Identity

private theorem penaltyColumn {X : Type} {V : X → Type}
    (tailRows : Supply String String (fields String String (resultKind V)) afterOffset)
    (other : Nat) (x : Option Nat) (comparison : Nat) (p : ConsecutivePayments String String)
    (q : BookSanctions.Case String String) (b : Nat) (contract : BookPayments.Contract) :
    let rows := plus p b other contract (withCharges p q (withOffset q x comparison tailRows))
    rows relief wantReview.1.1.1 = reviewItem p q (resultKind V) ∧
    rows offsetRoot wantOffset.1.1.1.1.1 = offsetItem q x comparison V := by
  dsimp only
  constructor
  · simp only [plus,withCharges,add,dif_neg wantReview.1.1.2,dif_neg wantReview.1.2,dif_neg wantReview.2,dif_pos rfl,dif_pos True.intro]
  simp only [plus,withCharges,withOffset,add,dif_neg wantOffset.1.1.1.1.2,dif_neg wantOffset.1.1.1.2,
    dif_neg wantOffset.1.1.2,dif_neg wantOffset.1.2,dif_neg wantOffset.2,dif_pos rfl,dif_pos True.intro]

theorem penalty_pinned (xs : Lawsuits String String) (y : (planOf File).Result)
    (w : Witness (planOf File).model ((planOf File).view xs) y) :
    triple File y .penalty = some (some 16) := by
  have pair := penaltyColumn (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 d) both cash (withIV limited 1500 endDate d provedIV S)))
    other (some 16) 40 limited Q 1500 c
  obtain ⟨v,eq,hit⟩ := reported File xs y w relief
  obtain ⟨z,_,post⟩ := reported File xs y w offsetRoot
  let value : Option Nat := v
  let payment : Nat × Nat := z
  have one : y.1 (.inr (some (.inl true))) = value := hit _ _ (by
    change (installed limited (receive cappedOut 5 d) 1500 1500 other endDate day amount
      ⟨none,.prohibited⟩ Cells relief).src.report value (.inr (some (.inl true))) = some value
    rw [lookup _ _ _ _ _ _ _ _ _ _ _ (show missing relief from by rfl)]
    exact congrArg (fun t => t.src.report value (.inr (some (.inl true)))) pair.1)
  have two : y.1 (.inr (some (.inl true))) = some 16 := post _ _ (by
    change (installed limited (receive cappedOut 5 d) 1500 1500 other endDate day amount
      ⟨none,.prohibited⟩ Cells offsetRoot).src.report payment (.inr (some (.inl true))) = some (some 16)
    rw [lookup _ _ _ _ _ _ _ _ _ _ _ (show missing offsetRoot from by rfl)]
    exact congrArg (fun t => t.src.report payment (.inr (some (.inl true)))) pair.2)
  exact eq.trans (congrArg some (one.symm.trans two))

end Obligations.Audit.BookFill.ChargeTests
