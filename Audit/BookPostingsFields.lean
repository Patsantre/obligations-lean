import Audit.BookPostingsPlan
namespace Obligations.Audit.BookPostings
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
variable (path : DebtPath String)
local notation "N" => combineSource G (pathBlock String) (pathApart String) H (pathRows path invoice j)
local notation "J" => pluralBlock groupCase
local notation "Y₀" => combineSource M (groupBlock groupCase) (groupApart groupCase) N (groupSource groupCase)
local notation "Z" => workBundle groupCase
variable (mode : BookCoercion.Reading)
local notation "U" => combineSource J (workBlock String) (workApart groupCase) Y₀ (workSource (BookCoercion.job mode))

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


open BookProbate (observed rowsAt)
local notation "Y" => rowsAt part objected intact yes seq

def cash (p : DebtPath String) := (estateInput p).ledger.balance
  p.estate.cut p.estate.known (fun _ n => n)

theorem read105 (valid : PathOK path) (o : O₀)
    (ok : accepted path mode part objected intact yes seq delta xs o) :
    pathOutcome path (Y o) ∧ observed (Y o) = cash path := by
  have sol := (extract _ _ _ _ _ _ _ _ _ _ ok).2.1
  have p := path_read path invoice j terms₀ sarbash valid attempt_ok (Y o)
    (fun i => sol (.inl (.inl (.inl (.inl (.inr i))))))
  exact ⟨p,(p.2.2.2.2.2.2.2.1 []).symm⟩

theorem bounds (o : O₀) (ok : accepted path mode part objected intact yes seq delta xs o) : 0 ≤ delta ∧ delta ≤ 30 := by
  have bank := (extract _ _ _ _ _ _ _ _ _ _ ok).1
  obtain ⟨m,mw,total,_,e,_⟩ := (BookBankGap.ledger_range (L over) award2 50 none
    check2.2.2.2.2.2.2.2 delta sarbash (by decide) (by intro _ h; contradiction) _).mp bank
  have le : m.bank ≤ 30 := mw.1.1.2.1
  change (m.bank : Int) - 0 = delta at e
  omega

theorem exists105 (valid : PathOK path) :
    (∃ u, accepted path mode part objected intact yes seq delta xs u) ↔ 0 ≤ delta ∧ delta ≤ 30 := by
  constructor
  · rintro ⟨u,h⟩; exact bounds _ _ _ _ _ _ _ _ _ _ h
  intro limits
  have works := (plan_exact path mode part objected intact yes seq delta valid).mpr limits
  exact ((BookColumns.compatible ..).mp works (stamp endDate 8 xs) rfl).2

theorem answer105 (valid : PathOK path)
    (out : Except StatutoryDebt.Issue (StatutoryDebt.Balance String Nat)) :
    (∃ o, accepted path mode part objected intact yes seq delta xs o ∧ observed (Y o) = out) ↔
      (0 ≤ delta ∧ delta ≤ 30) ∧ cash path = out := by
  constructor
  · rintro ⟨o,h,e⟩
    exact ⟨bounds _ _ _ _ _ _ _ _ _ _ h,(read105 _ _ _ _ _ _ _ _ _ valid o h).2.symm.trans e⟩
  rintro ⟨b,rfl⟩
  obtain ⟨o,h⟩ := (exists105 path mode part objected intact yes seq delta xs valid).mpr b
  exact ⟨o,h,(read105 _ _ _ _ _ _ _ _ _ valid o h).2⟩

end Obligations.Audit.BookPostings
