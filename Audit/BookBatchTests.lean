import Audit.BookBatchScope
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
local notation "S" => withTitle limited splitSale provedIV 5 endDate enteredIV paidIV A
local notation "Rows105" => (plus limited 1500 100 c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 splitSale) both 1200 (withIV limited 1500 endDate splitSale provedIV S))))))

theorem linked_control {I : Type} (files : I → Lawsuits String String) (edge : I → I → Prop)
    (low : 0 ≤ delta) (high : delta ≤ 30) :
    linkedResults limited (receive cappedOut 5 splitSale) 1500 1500 100 endDate 8 0
      ⟨none,.prohibited⟩ sarbash Rows105 files edge := by
  have good := (wholeCase_exact part objected intact yes seq delta).mpr ⟨low,high⟩
  have fixed := all_static limited Q 1500 100 c cappedOut endDate (some 16) 40 staff (evidence true)
    none ordinary both 1200 5 splitSale provedIV enteredIV paidIV BookBankGap.actual (some delta)
    K C F (till_last groupCase counter)
  apply (linked_exact limited (receive cappedOut 5 splitSale) 1500 1500 100 endDate 8 0
    ⟨none,.prohibited⟩ sarbash Rows105 files edge (by decide) fixed good).mpr
  intro i j _
  simp [lo,hi]

end Obligations.Audit.BookFill.ChargeTests

namespace Obligations.Audit.BookFill
private def batchChain (i j : Nat) := j = i + 1
private def lower (i : Nat) := if i = 2 then 7 else 2
private def upper (i : Nat) := if i = 0 then 5 else 9

theorem indirect_conflict :
    (∀ i j, batchChain i j → lower i ≤ upper j ∧ lower j ≤ upper i) ∧
    ¬ ∃ n : Nat → Nat, (∀ i, lower i ≤ n i ∧ n i ≤ upper i) ∧
      ∀ i j, batchChain i j → n i = n j := by
  constructor
  · intro i j h
    unfold batchChain at h
    unfold lower upper
    constructor <;> split <;> split <;> omega
  rw [intervals_exact]
  intro all
  have bad : 7 ≤ 5 := all 2 0 (.reverse (.step (.direct (j := 1) rfl) (.direct rfl)))
  omega

end Obligations.Audit.BookFill
