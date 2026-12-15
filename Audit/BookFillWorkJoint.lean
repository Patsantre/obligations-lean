import Audit.BookFillWorkTests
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
local notation "J" => pluralBlock groupCase
local notation "Y" => combineSource M (groupBlock groupCase) (groupApart groupCase) N (groupSource groupCase)
local notation "Z" => workBundle groupCase
local notation "U" => combineSource J (workBlock String) (workApart groupCase) Y (workSource repair)
def complete77 (delta : Int) (report : Report32) (y : BookBankGap.Field → Int)
    (answers : Block.values (workBundle groupCase)) (n : Nat) :=
  jointBlock limited Q ⟨none,.prohibited⟩ [later] 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    BookBankGap.actual (some delta) Z U Tests.tail report y answers n

theorem complete77_exact (delta : Int) (report : Report32) (y : BookBankGap.Field → Int)
    (answers : Block.values (workBundle groupCase)) (n : Nat) :
    complete77 delta report y answers n ↔ n = 0 ∧ report = observed enteredIV ∧
      BookBankGap.possible BookBankGap.actual (some delta) sarbash y ∧
      Block.solved ⟨none,.prohibited⟩ sarbash Z U answers := by
  obtain ⟨run,before,after,_,link,pr,_⟩ := limited_run
  have allowed := (BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl
  unfold complete77
  rw [jointBlock_exact limited Q ⟨none,.prohibited⟩ [later] 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    BookBankGap.actual (some delta) Z U Tests.tail report y answers
    checked run before after (by decide) (by rw [pr]; decide) link (fault_valid true) staff_link
    (by rfl) complete_sale (by unfold balancedBefore; decide) proved_ok registeredIV allowed,
    and_iff_right matching.2]
  apply and_congr_left
  intro _
  change (0 ≤ n ∧ n ≤ 0) ↔ n = 0
  omega


theorem combined77 (delta : Int) (report : Report32) (y : BookBankGap.Field → Int)
    (answers : Block.values (workBundle groupCase)) (n : Nat) :
    complete77 delta report y answers n ↔
      complete63 delta report y (fun i => answers (.inl i)) n ∧
        Block.solved ⟨none,.prohibited⟩ sarbash (workBlock String)
          (workSource repair) (fun i => answers (.inr i)) := by
  rw [complete77_exact,complete63_exact]
  constructor
  · rintro ⟨a,b,c,h⟩
    exact ⟨⟨a,b,c,fun i => h (.inl i)⟩,fun i => h (.inr i)⟩
  rintro ⟨⟨a,b,c,h⟩,k⟩
  refine ⟨a,b,c,?_⟩
  rintro (i|i)
  · exact h i
  exact k i


theorem actual77 :
    ∃ answers : Block.values Z, workConclusions repair (fun i => answers (.inr i)) ∧
      ∀ report y other n, complete77 17 report y other n ↔
        n = 0 ∧ report = observed enteredIV ∧ y = BookBankGap.sheet ⟨17,33,0⟩ (0,0) ∧
          other = answers := by
  obtain ⟨old,_,_,previous⟩ := actual63
  have valid := work_valid repair ⟨none,.prohibited⟩ sarbash repairOK
  obtain ⟨fresh,ok⟩ := Block.exists_solution _ _ _ _ valid
  let answers := combineValues J (workBlock String) (workApart groupCase) old fresh
  refine ⟨answers,work_read repair _ _ fresh repairOK ok,?_⟩
  intro report y other n
  rw [combined77,previous]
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

theorem rejected_double (y : BookBankGap.Field → Int) (report : Report32)
    (other : Block.values Z) (n : Nat)
    (twice : (other (.inr .extra)).1.primary + repair.flow.paid =
      2 * (other (.inr .expense)).additionalCost) :
    ¬ complete77 17 report y other n := by
  intro h
  obtain ⟨_,cost,left,_⟩ := amounts _ ((combined77 ..).mp h).2
  rw [cost,left] at twice
  exact (by decide : (5 : Nat) + 6 ≠ 2 * 11) twice

end Obligations.Audit.BookFill.ChargeTests
