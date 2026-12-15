import Audit.BookFillExchangeTests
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
variable (e : ExchangeCase groupCase)
local notation "E" => exchangeBundle groupCase
local notation "O" => combineSource Z (exchangeBlock String) (exchangeApart groupCase) U (exchangeSource e)
def complete80 (delta : Int) (report : Report32) (y : BookBankGap.Field → Int)
    (answers : Block.values (exchangeBundle groupCase)) (n : Nat) :=
  jointBlock limited Q ⟨none,.prohibited⟩ [later] 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    BookBankGap.actual (some delta) E O Tests.tail report y answers n

theorem complete80_exact (delta : Int) (report : Report32) (y : BookBankGap.Field → Int)
    (answers : Block.values (exchangeBundle groupCase)) (n : Nat) :
    complete80 e delta report y answers n ↔ n = 0 ∧ report = observed enteredIV ∧
      BookBankGap.possible BookBankGap.actual (some delta) sarbash y ∧
      Block.solved ⟨none,.prohibited⟩ sarbash E O answers := by
  obtain ⟨run,before,after,_,link,pr,_⟩ := limited_run
  have allowed := (BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl
  unfold complete80
  rw [jointBlock_exact limited Q ⟨none,.prohibited⟩ [later] 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    BookBankGap.actual (some delta) E O Tests.tail report y answers
    checked run before after (by decide) (by rw [pr]; decide) link (fault_valid true) staff_link
    (by rfl) complete_sale (by unfold balancedBefore; decide) proved_ok registeredIV allowed,
    and_iff_right matching.2]
  apply and_congr_left
  intro _
  change (0 ≤ n ∧ n ≤ 0) ↔ n = 0
  omega


theorem combined80 (delta : Int) (report : Report32) (y : BookBankGap.Field → Int)
    (answers : Block.values (exchangeBundle groupCase)) (n : Nat) :
    complete80 e delta report y answers n ↔
      complete77 delta report y (fun i => answers (.inl i)) n ∧
        Block.solved ⟨none,.prohibited⟩ sarbash (exchangeBlock String)
          (exchangeSource e) (fun i => answers (.inr i)) := by
  rw [complete80_exact,complete77_exact]
  constructor
  · rintro ⟨a,b,c,h⟩
    exact ⟨⟨a,b,c,fun i => h (.inl i)⟩,fun i => h (.inr i)⟩
  rintro ⟨⟨a,b,c,h⟩,k⟩
  refine ⟨a,b,c,?_⟩
  rintro (i|i)
  · exact h i
  exact k i


theorem actual80 :
    ∃ answers : Block.values E, Block.solved ⟨none,.prohibited⟩ sarbash (exchangeBlock String) (exchangeSource e)
      (fun i => answers (.inr i)) ∧
      ∀ report y other n, complete80 e 17 report y other n ↔
        n = 0 ∧ report = observed enteredIV ∧ y = BookBankGap.sheet ⟨17,33,0⟩ (0,0) ∧
          other = answers := by
  obtain ⟨old,_,previous⟩ := actual77
  have valid := exchange_valid e ⟨none,.prohibited⟩ sarbash
  obtain ⟨fresh,ok⟩ := Block.exists_solution _ _ _ _ valid
  let answers := combineValues Z (exchangeBlock String) (exchangeApart groupCase) old fresh
  refine ⟨answers,ok,?_⟩
  intro report y other n
  rw [combined80,previous]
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

theorem rejected_excess (y : BookBankGap.Field → Int) (report : Report32)
    (other : Block.values E) (n : Nat)
    (over : other (.inr .reciprocal) 11) :
    ¬ complete80 returned 17 report y other n := by
  intro h
  exact (restored_later _ ((combined80 ..).mp h).2).2.1 over

theorem distinct_dates (a b : Block.values E) (report : Report32) (y : BookBankGap.Field → Int)
    (late : complete80 returned 17 report y a 0)
    (early : complete80 immediate 17 report y b 0) :
    a (.inr .notice) ≠ b (.inr .notice) ∧
    (∀ i, a (.inl i) = b (.inl i)) := by
  obtain ⟨old,_,first⟩ := actual77
  obtain ⟨late0,h1⟩ := (combined80 ..).mp late
  obtain ⟨early0,h2⟩ := (combined80 ..).mp early
  have off : (a (.inr .notice)).effective = false := (restored_later _ h1).2.2.2.1
  have on_ : (b (.inr .notice)).effective = true := (fees _ sarbash h2).2.1
  constructor
  · intro eq
    rw [eq,on_] at off
    contradiction
  intro i
  exact congrFun (((first ..).mp late0).2.2.2.trans ((first ..).mp early0).2.2.2.symm) i

theorem simultaneous_tests :
    ∃ a b c, let result := observed enteredIV
             let bank := BookBankGap.sheet ⟨17,33,0⟩ (0,0)
             complete80 returned 17 result bank a 0 ∧
             complete80 immediate 17 result bank b 0 ∧
             complete80 noProof 17 result bank c 0 ∧
             a (.inr .notice) ≠ b (.inr .notice) ∧
             (∀ i, a (.inl i) = b (.inl i)) ∧
             (c (.inr .condition)).1 = .evidenceMissing := by
  obtain ⟨a,_,ha⟩ := actual80 returned
  obtain ⟨b,_,hb⟩ := actual80 immediate
  obtain ⟨c,hc0,hc⟩ := actual80 noProof
  have one := (ha _ _ a 0).mpr ⟨rfl,rfl,rfl,rfl⟩
  have two := (hb _ _ b 0).mpr ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨different,prior⟩ := distinct_dates a b _ _ one two
  exact ⟨a,b,c,one,two,(hc ..).mpr ⟨rfl,rfl,rfl,rfl⟩,different,prior,(evidence_gap _ hc0).1⟩

end Obligations.Audit.BookFill.ChargeTests
