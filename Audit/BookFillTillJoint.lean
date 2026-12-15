import Audit.BookFillTillTests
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
variable (e : ExchangeCase groupCase)
local notation "E" => exchangeBundle groupCase
local notation "O" => combineSource Z (exchangeBlock String) (exchangeApart groupCase) U (exchangeSource e)
local notation "K" => tillBundle groupCase counter
local notation "C" => combineSource E (tillBlock counter) (tillApart groupCase counter) O (tillSource counter)
def complete92 (delta : Int) (report : Report32) (y : BookBankGap.Field → Int)
    (answers : Block.values (tillBundle groupCase counter)) (n : Nat) :=
  jointBlock limited Q ⟨none,.prohibited⟩ [later] 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    BookBankGap.actual (some delta) K C Tests.tail report y answers n

theorem complete92_exact (delta : Int) (report : Report32) (y : BookBankGap.Field → Int)
    (answers : Block.values (tillBundle groupCase counter)) (n : Nat) :
    complete92 e delta report y answers n ↔ n = 0 ∧ report = observed enteredIV ∧
      BookBankGap.possible BookBankGap.actual (some delta) sarbash y ∧
      Block.solved ⟨none,.prohibited⟩ sarbash K C answers := by
  obtain ⟨run,before,after,_,link,pr,_⟩ := limited_run
  have allowed := (BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl
  unfold complete92
  rw [jointBlock_exact limited Q ⟨none,.prohibited⟩ [later] 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    BookBankGap.actual (some delta) K C Tests.tail report y answers
    checked run before after (by decide) (by rw [pr]; decide) link (fault_valid true) staff_link
    (by rfl) complete_sale (by unfold balancedBefore; decide) proved_ok registeredIV allowed,
    and_iff_right matching.2]
  apply and_congr_left
  intro _
  change (0 ≤ n ∧ n ≤ 0) ↔ n = 0
  omega


theorem combined92 (delta : Int) (report : Report32) (y : BookBankGap.Field → Int)
    (answers : Block.values (tillBundle groupCase counter)) (n : Nat) :
    complete92 e delta report y answers n ↔
      complete80 e delta report y (fun i => answers (.inl i)) n ∧
        Block.solved ⟨none,.prohibited⟩ sarbash (tillBlock counter)
          (tillSource counter) (fun i => answers (.inr i)) := by
  rw [complete92_exact,complete80_exact]
  constructor
  · rintro ⟨a,b,c,h⟩
    exact ⟨⟨a,b,c,fun i => h (.inl i)⟩,fun i => h (.inr i)⟩
  rintro ⟨⟨a,b,c,h⟩,k⟩
  refine ⟨a,b,c,?_⟩
  rintro (i|i)
  · exact h i
  exact k i


theorem actual92 :
    ∃ answers : Block.values K, Block.solved ⟨none,.prohibited⟩ sarbash (tillBlock counter) (tillSource counter)
      (fun i => answers (.inr i)) ∧
      ∀ report y other n, complete92 e 17 report y other n ↔
        n = 0 ∧ report = observed enteredIV ∧ y = BookBankGap.sheet ⟨17,33,0⟩ (0,0) ∧
          other = answers := by
  obtain ⟨old,_,previous⟩ := actual80 e
  have valid := till_valid counter ⟨none,.prohibited⟩ sarbash counter_link.checked
  obtain ⟨fresh,ok⟩ := Block.exists_solution _ _ _ _ valid
  let answers := combineValues E (tillBlock counter) (tillApart groupCase counter) old fresh
  refine ⟨answers,ok,?_⟩
  intro report y other n
  rw [combined92,previous]
  constructor
  · rintro ⟨⟨a,b,c,h⟩,k⟩
    have eq := Block.unique _ _ _ _ valid _ _ k ok
    refine ⟨a,b,c,?_⟩
    funext i
    cases i with
    | inl i => exact congrFun h i
    | inr i => exact congrFun eq i
  rintro ⟨a,b,c,rfl⟩
  exact ⟨⟨a,b,c,rfl⟩,ok⟩

theorem rejected_gross (y : BookBankGap.Field → Int) (report : Report32)
    (other : Block.values K) (n : Nat)
    (gross : (other (.inr .recipient)).credited = 1500 ∨
      (other (.inr .payer)).acquiredPrincipal = 1500) :
    ¬ complete92 e 17 report y other n := by
  intro h
  obtain ⟨credit,acquired,_⟩ := counter_test _ ((combined92 ..).mp h).2
  rcases gross with a|b
  · exact (by decide : (1500 : Nat) ≠ 1000) (a.symm.trans credit)
  exact (by decide : (1500 : Nat) ≠ 1000) (b.symm.trans acquired)

theorem rejected_fee (y : BookBankGap.Field → Int) (report : Report32)
    (other : Block.values K) (n : Nat)
    (fee : (other (.inr .fee)).result.remaining.principal = 1991) :
    ¬ complete92 e 17 report y other n := by
  intro h
  obtain ⟨_,_,_,_,_,left,_⟩ := counter_test _ ((combined92 ..).mp h).2
  exact (by decide : (1991 : Nat) ≠ 2000) (fee.symm.trans left)

end Obligations.Audit.BookFill.ChargeTests
