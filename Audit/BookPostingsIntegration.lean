import Audit.BookPostingsCollision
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

variable (p e n : Nat) (v : Option Nat)
def requested (k : Option Nat) : Prop :=
  ∃ o, accepted (file p e k) mode part objected intact yes seq delta xs o ∧
       observed (Y o) = .ok (receipt p n)

local notation "request" => requested mode part objected intact yes seq delta xs p e n

theorem exact105 :
    request v ↔ (0 ≤ delta ∧ delta ≤ 30) ∧ fits p e v n := by
  unfold requested
  rw [answer105 _ _ _ _ _ _ _ _ _ (valid p e v),result_exact]

theorem audited105 :
    checked p e v ∧ request v ↔ (0 ≤ delta ∧ delta ≤ 30) ∧
      ∃ k, v = some k ∧ p ≤ 100 ∧ p + e ≤ k ∧ p + n = min 100 (k-e) := by
  unfold requested
  rw [answer105 _ _ _ _ _ _ _ _ _ (valid p e v),← strict_exact]
  exact and_left_comm

theorem forced105 (b : 0 ≤ delta ∧ delta ≤ 30) :
    (∀ k, spent p e ≤ k → request (some k)) ↔ request none := by
  unfold requested
  simp only [answer105 _ _ _ _ _ _ _ _ _ (valid p e _),b,true_and]
  exact forced p e n

theorem ambiguous105 :
    (∃ o, accepted collision mode part objected intact yes seq delta xs o ∧
      observed (Y o) = .error (.ledger .ambiguousOrder)) ↔ 0 ≤ delta ∧ delta ≤ 30 := by
  rw [answer105 _ _ _ _ _ _ _ _ _ collision_ok,and_iff_left same_time]

theorem chain105 (ok : PathOK path)
    (link : pathLink path limited splitSale provedIV 5 endDate enteredIV examined)
    (o : O₀) (h : accepted path mode part objected intact yes seq delta xs o)
    (row : StatutoryDebt.Balance String Nat)
    (seen : observed (Y o) = .ok row) (recover : row.recoverable = some n) :
    ∃ pos, reviewed limited splitSale provedIV 5 endDate enteredIV examined = .ok (some pos) ∧
      pos.discharged + path.running.credited.foldr (fun r t => r.2 + t) 0 +
      ((Y o .defence).2.1 - row.afterPayments) + n + (row.afterPayments - n) =
        (assignedValue splitSale provedIV).holderLeft := by
  obtain ⟨facts,eq⟩ := read105 _ _ _ _ _ _ _ _ _ ok o h
  obtain ⟨pos,review,amount⟩ := path_balance _ _ _ _ _ _ _ _ ok link
  have read := eq.symm.trans seen
  obtain ⟨le,cap⟩ := StatutoryDebt.Case.balanceBound (estateInput path).ledger _ _ _ row read
  have upper := cap n recover
  have same := congrArg Prod.fst facts.2.2.1
  change (Y o .defence).2.1 = path.running.account.remaining at same
  change row.afterPayments ≤ path.running.account.remaining at le
  change pos.discharged + path.running.credited.foldr (fun r t => r.2 + t) 0 +
    path.running.account.remaining = _ at amount
  exact ⟨pos,review,by omega⟩

end Obligations.Audit.BookPostings
