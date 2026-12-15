import Audit.BookRepriceTransfer
import Audit.BookRepriceBalance
namespace Obligations.Audit.BookReprice
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
open ParagraphSources
open PerformanceInKind BookFill BookFill.ChargeTests BookReadings
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
open Origin
variable (t : BookSanctions.Terms String String)
local notation "Q" => ctx t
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
local notation "K" => tillBundle groupCase (atCounter t)
local notation "C" => combineSource E (tillBlock (atCounter t)) (tillApart groupCase (atCounter t)) O (tillSource (atCounter t))

open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "F" => finish part objected intact yes seq
local notation "T" => Block.add K C (closeRows F K (till_last groupCase (atCounter t)))
variable (x : Option Nat) (gap : Option Int)
local notation "A" => withBank BookBankGap.actual gap T
local notation "S" => withTitle limited partialSale provedIV 5 endDate enteredIV accountMinor A
local notation "Items" => (plus limited 1500 100 c (withCharges limited Q
  (withOffset Q x 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 partialSale) both 300 (withIV limited 1500 endDate partialSale provedIV S))))))
local notation "TermsD" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "D" => rest TermsD Items
local notation "R" => refsAt (location limited endDate 8 D)
local notation "W" => whole limited (receive cappedOut 5 partialSale) 1500 1500 100 endDate 8 500 D



local notation "PlanD" => BookColumns.plan R W
local notation "TagD" => BookFill.Documents.docketKey cappedOut endDate 8 500 5 partialSale
local notation "ScopeD" => BookChronology.histories endDate 8

set_option maxHeartbeats 9000000
local notation "OutD" => receive cappedOut 5 partialSale

open BookAfterCut (Policy coherent total follows)
open BookLife (History Pick)
variable (r : Policy) (q : Demand)
local notation "Source" => BookGround.audit105 t part objected intact yes seq x gap

def consistent (g : Pick) :=
  ∃ data picks, ∀ i : Version, BookInside.certified limited (fileAt i) 1500 1500 100 endDate
    8 (amount i) TermsD sarbash Items data picks g (fun _ => True)

theorem restore (g : Pick) (h : consistent t part objected intact yes seq x gap g) :
    Source := by
  obtain ⟨o,picks,all⟩ := h
  obtain ⟨v,w,ok,_⟩ := all none
  apply (BookGround.exact R PlanD TagD sarbash ScopeD ⟨stamp endDate 8 [],rfl⟩
    (fun u _ i => BookFill.active limited OutD 1500 1500 100 endDate 8 500 TermsD Items i.1 _)).mpr
  exact ⟨v,w,ok⟩

theorem reuse (h : Source) :
    ∃ data picks, ∀ g, total g → ∀ i : Version,
      BookInside.certified limited (fileAt i) 1500 1500 100 endDate 8 (amount i)
        TermsD sarbash Items data picks g (fun _ => True) :=
  move limited OutD 1500 1500 100 endDate 8 500 TermsD sarbash Items fileAt (fun _ => 8) amount
    (by decide) (BookDiagnosis.Positive.stable t part objected intact yes seq x gap) h same

theorem useAll (g : Pick) (hg : total g) :
    consistent t part objected intact yes seq x gap g ↔ Source := by
  refine ⟨restore _ _ _ _ _ _ _ _ _,fun h => ?_⟩
  obtain ⟨o,picks,all⟩ := reuse t part objected intact yes seq x gap h
  exact ⟨o,picks,all g hg⟩

def strict :=
  ∃ g, total g ∧ follows r g ∧ consistent t part objected intact yes seq x gap g ∧
    ∀ i xs n, q i xs n → g (signature i xs) = n ∧ BookLife.cap (BookLife.result (details i) xs) = some n

def staged :=
  ∃ g, total g ∧ follows r g ∧ consistent t part objected intact yes seq x gap g ∧
    ∀ i xs n, q i xs n → n ≤ g (signature i xs) ∧ BookLife.cap (BookLife.result (details i) xs) = some n

theorem strict105 :
    strict t part objected intact yes seq x gap r q ↔
      Source ∧ correct q ∧ coherent r (project q) := by
  rw [shared]
  constructor
  · rintro ⟨g,hg,order,ok,hit⟩
    exact ⟨restore _ _ _ _ _ _ _ _ g ok,fun i xs n h => (hit i xs n h).2,
      g,hg,order,fun i xs n h => (hit i xs n h).1⟩
  rintro ⟨ok,ans,g,hg,order,hit⟩
  exact ⟨g,hg,order,(useAll _ _ _ _ _ _ _ _ g hg).mpr ok,
    fun i xs n h => ⟨hit i xs n h,ans i xs n h⟩⟩

theorem staged105 :
    staged t part objected intact yes seq x gap r q ↔
      Source ∧ correct q ∧ ∀ i xs n, q i xs n → n ≤ BookAfterCut.hi (signature i xs) := by
  constructor
  · rintro ⟨g,hg,_,ok,hit⟩
    exact ⟨restore _ _ _ _ _ _ _ _ g ok,fun i xs n h => (hit i xs n h).2,
      fun i xs n h => Nat.le_trans (hit i xs n h).1 (hg _ (usableAt i xs)).2⟩
  rintro ⟨ok,ans,hit⟩
  have tot : total BookAfterCut.hi := fun _ h => ⟨h,Nat.le_refl _⟩
  exact ⟨_,tot,fun a b _ _ h => (BookAfterCut.ends r a b h).2,
    (useAll _ _ _ _ _ _ _ _ _ tot).mpr ok,fun i xs n h => ⟨hit i xs n h,ans i xs n h⟩⟩

end Obligations.Audit.BookReprice
