import Audit.BookFillPathTests
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
local notation "Q" => ctx policy
local notation "G" => securityBlock String
local notation "P" => snd2.suspension.get (by rfl)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

local notation "H" => combineSource (guarantee String) (priceBlock String) (distinctPrice String)
  (guaranteeSource (L over) "кандидат" snd2.review P) (priceSource invoice true 50)

open BookCashContractTests (j)
local notation "M" => successionBlock String
local notation "N" => combineSource G (pathBlock String) (pathApart String) H (pathRows continued invoice j)
def complete54 (delta : Int) (report : Report32) (y : BookBankGap.Field → Int)
    (answers : Block.values (successionBlock String)) (n : Nat) :=
  jointBlock limited Q ⟨none,.prohibited⟩ [later] 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    BookBankGap.actual (some delta) M N Tests.tail report y answers n

theorem complete54_exact (delta : Int) (report : Report32) (y : BookBankGap.Field → Int)
    (answers : Block.values (successionBlock String)) (n : Nat) :
    complete54 delta report y answers n ↔ n = 0 ∧ report = observed enteredIV ∧
      BookBankGap.possible BookBankGap.actual (some delta) sarbash y ∧
      Block.solved ⟨none,.prohibited⟩ sarbash M N answers := by
  obtain ⟨run,before,after,_,link,pr,_⟩ := limited_run
  have allowed := (BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl
  unfold complete54
  rw [jointBlock_exact limited Q ⟨none,.prohibited⟩ [later] 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    BookBankGap.actual (some delta) M N Tests.tail report y answers
    checked run before after (by decide) (by rw [pr]; decide) link (fault_valid true) staff_link
    (by rfl) complete_sale (by unfold balancedBefore; decide) proved_ok registeredIV allowed,
    and_iff_right matching.2]
  apply and_congr_left
  intro _
  change (0 ≤ n ∧ n ≤ 0) ↔ n = 0
  omega


theorem combined54 (delta : Int) (report : Report32) (y : BookBankGap.Field → Int)
    (answers : Block.values (successionBlock String)) (n : Nat) :
    complete54 delta report y answers n ↔
      complete49 delta report y (fun i => answers (.inl i)) n ∧
        Block.solved ⟨none,.prohibited⟩ sarbash (pathBlock String)
          (pathRows continued invoice j) (fun i => answers (.inr i)) := by
  rw [complete54_exact,complete49_exact]
  constructor
  · rintro ⟨a,b,c,h⟩
    exact ⟨⟨a,b,c,fun i => h (.inl i)⟩,fun i => h (.inr i)⟩
  rintro ⟨⟨a,b,c,h⟩,k⟩
  refine ⟨a,b,c,?_⟩
  rintro (i|i)
  · exact h i
  exact k i

theorem actual54 :
    ∃ answers : Block.values M, pathOutcome continued (fun i => answers (.inr i)) ∧
      balancedPrice (L over) invoice (fun i => answers (.inl (.inr i))) ∧
      ∀ report y other n, complete54 17 report y other n ↔
        n = 0 ∧ report = observed enteredIV ∧ y = BookBankGap.sheet ⟨17,33,0⟩ (0,0) ∧
          other = answers := by
  obtain ⟨old,balance,previous⟩ := actual49
  obtain ⟨fresh,ok⟩ := path_exists continued invoice j ⟨none,.prohibited⟩ sarbash path_ok attempt_ok
  let answers := combineValues G (pathBlock String) (pathApart String) old fresh
  refine ⟨answers,path_read continued invoice j _ _ path_ok attempt_ok _ ok,balance,?_⟩
  intro report y other n
  rw [combined54,previous]
  constructor
  · rintro ⟨⟨a,b,c,h⟩,k⟩
    have eq := Block.unique _ _ _ _ (path_legal continued invoice j _ _ path_ok attempt_ok) _ _ k ok
    refine ⟨a,b,c,?_⟩
    funext i
    cases i with
    | inl i => exact congrFun h i
    | inr i => exact congrFun eq i
  rintro ⟨a,b,c,rfl⟩
  exact ⟨⟨a,b,c,rfl⟩,ok⟩

theorem refused_extra :
    ¬ pathLink continued limited splitSale provedIV 5 endDate enteredIV
      {examined with findings := [ruling 0]} := by
  rintro ⟨_,_,_,_,_,_,pos,h,_,_,_,amt,_⟩
  have eq := congrArg (fun x : Except ClaimTransfer.Priority.Problem
      (Option (ClaimTransfer.Bargain.Position String String Unit)) => x.toOption.join.map (fun v => v.assigned)) h
  change some 500 = some pos.assigned at eq
  rw [amt] at eq
  exact (show (500 : Nat) ≠ 350 by decide) (Option.some.inj eq)

end Obligations.Audit.BookFill.ChargeTests
