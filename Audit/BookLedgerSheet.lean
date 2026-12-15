import Audit.BookLedgerUnique
namespace Obligations.Audit.BookLedger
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
local notation "N" => combineSource G (pathBlock String) (pathApart String) H (pathRows continued invoice j)
local notation "J" => pluralBlock groupCase
local notation "Y" => combineSource M (groupBlock groupCase) (groupApart groupCase) N (groupSource groupCase)
local notation "Z" => workBundle groupCase
variable (mode : BookCoercion.Reading)
local notation "U" => combineSource J (workBlock String) (workApart groupCase) Y (workSource (BookCoercion.job mode))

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

open Composition
def posted (o : O₀) :=
  ∃ locals, Witness (registry R (BookColumns.plan R W) (domain (histories endDate 8) sarbash))
    (assess (stamp endDate 8 xs) sarbash) (o,locals)

theorem posted_iff (o : O₀) :
    posted mode part objected intact yes seq delta xs o ↔
    accepted mode part objected intact yes seq delta xs o := by
  unfold posted accepted registry
  rw [RegistryIdentity.exact]
  exact BookColumns.joint R W (stamp endDate 8 xs) sarbash o

def single (o : O₀) :=
  (∀ files, posted mode part objected intact yes seq delta files o) ∧
  ∀ files u, posted mode part objected intact yes seq delta files u → u = o

theorem decode (o : O₀) (ok : accepted mode part objected intact yes seq delta xs o) :
    (0 ≤ delta ∧ delta ≤ 30) ∧ bankAt o .bank = delta ∧ bankAt o .principal = 50 - delta ∧
    workAt part objected intact yes seq o .court = BookReadingCase.amount mode := by
  have bank := (extract _ _ _ _ _ _ _ _ _ ok).1
  obtain ⟨m,mw,total,_,e,eq⟩ := (BookBankGap.ledger_range (L over) award2 50 none
    check2.2.2.2.2.2.2.2 delta sarbash (by decide) (by intro _ h; contradiction) _).mp bank
  have le : m.bank ≤ 30 := mw.1.1.2.1
  change (m.bank : Int) - 0 = delta at e
  rw [eq]
  refine ⟨by omega,?_,?_,(every _ _ _ _ _ _ _ _ _ ok).1.1⟩
  · change (m.bank : Int) = delta
    omega
  · change (m.principal : Int) = 50 - delta
    omega

theorem single105 :
    (∃ o, single mode part objected intact yes seq delta o) ↔ 0 ≤ delta ∧ delta ≤ 30 := by
  constructor
  · rintro ⟨o,h,_⟩
    have ok := (posted_iff _ _ _ _ _ _ _ _ _).mp (h [])
    exact (decode mode part objected intact yes seq delta [] o ok).1
  intro bounds
  have ok := (BookWitness.reading_works mode part objected intact yes seq delta).mpr bounds
  have good := (BookColumns.compatible ..).mp ok
  obtain ⟨_,o,h⟩ := good (stamp endDate 8 []) rfl
  refine ⟨o,?_,?_⟩
  · intro files
    obtain ⟨_,u,g⟩ := good (stamp endDate 8 files) rfl
    have same := unique105 mode part objected intact yes seq delta [] files o u h g
    rw [same]
    exact (posted_iff ..).mpr g
  · intro files u g
    exact unique105 mode part objected intact yes seq delta files [] u o ((posted_iff ..).mp g) h

end Obligations.Audit.BookLedger
