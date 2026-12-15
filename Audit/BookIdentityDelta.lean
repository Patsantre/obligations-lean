import Audit.BookIdentityBankView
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

open Composition
def shareAt (f : Identity.Case String String sarbash) (y : (planOf f).Result) :
    Option Shares := y.2 (bank20,())
def chargeAt (f : Identity.Case String String sarbash) (y : (planOf f).Result) :
    Option (Nat × Nat) := y.2 (bank22,())

def requiresDelta (f : Identity.Case String String sarbash) (n : Int) :=
  ∀ xs y, Witness (planOf f).model ((planOf f).view xs) y →
    ∃ (s : Shares) (v : Nat × Nat), shareAt f y = some s ∧ chargeAt f y = some v ∧
      (s.bank : Int) = n + v.2

theorem observedDelta : requiresDelta File delta :=
  bank_observed part objected intact yes seq delta other day amount cash d acct sale deal valid docOK bank

end Obligations.Audit.BookFill.ChargeTests

namespace Obligations.Audit.BookFill.ChargeTests
open Consistency Composition BookReadings BookChronology Identity
theorem same_delta {f g : Identity.Case String String sarbash} {n m : Int}
    (a : requiresDelta f n) (b : requiresDelta g m)
    (xs ys : Lawsuits String String) (y : (planOf f).Result) (z : (planOf g).Result)
    (w : Witness (planOf f).model ((planOf f).view xs) y)
    (v : Witness (planOf g).model ((planOf g).view ys) z)
    (eq : shareAt f y = shareAt g z) (eq' : chargeAt f y = chargeAt g z) : n = m := by
  obtain ⟨s,t,hs,ht,x⟩ := a xs y w
  obtain ⟨u,k,hu,hk,y'⟩ := b ys z v
  have e : s = u := Option.some.inj (hs.symm.trans (eq.trans hu))
  have p : t = k := Option.some.inj (ht.symm.trans (eq'.trans hk))
  subst u
  subst k
  omega

end Obligations.Audit.BookFill.ChargeTests
