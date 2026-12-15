import Audit.BookLifeJoint
namespace Obligations.Audit.BookDiagnosis.Positive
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

open BookLife
variable (f : Facts) (ask : History → Nat → Prop)
local notation "Joint" => Filing.joint limited OutD 1500 1500 100 endDate 8 500 TermsD sarbash Items
  ParagraphReview.paragraphs
local notation "CertifiedD" => BookGround.audit105 t part objected intact yes seq x gap

def identical := Joint ask ∧ ∀ y n, ask y n → cap (result f y) = some n

def staged :=
  ∃ pick : Pick, Joint (fun y v => ∃ n, ask y n ∧ v = pick (key y)) ∧
    ∀ y n, ask y n → reports f (y,n) (pick (key y))

theorem base (req : History → Nat → Prop) : Joint req ↔
    CertifiedD ∧ (∀ y n, req y n → BookEffective.legal (key y) n) ∧
      ∀ y n z m, req y n → req z m → key y = key z → n = m := by
  rw [← reduced t part objected intact yes seq x gap []]
  exact Filing.joint_iff limited OutD 1500 1500 100 endDate 8 500 TermsD sarbash Items []
    ParagraphReview.paragraphs req (by decide) (stable t part objected intact yes seq x gap)
    (ParagraphReview.covers _)

theorem identical_iff :
    identical t part objected intact yes seq x gap f ask ↔
    (CertifiedD ∧ (∀ y n, ask y n → BookEffective.legal (key y) n) ∧
      ∀ y n z m, ask y n → ask z m → key y = key z → n = m) ∧
    ∀ y n, ask y n → cap (result f y) = some n := by
  rw [identical,base]

def ceiling : Pick := fun d => min d.collectible (d.upper+d.concurrent)

theorem staged_iff :
    staged t part objected intact yes seq x gap f ask ↔
    CertifiedD ∧ ∀ y n, ask y n → reports f (y,n) (ceiling (key y)) := by
  constructor
  · rintro ⟨pick,ok,h⟩
    rw [base] at ok
    refine ⟨ok.1,?_⟩
    intro y n r
    exact ⟨(h y n r).1,Nat.le_trans (h y n r).2 (ok.2.1 y _ ⟨n,r,rfl⟩).2⟩
  rintro ⟨ok,h⟩
  refine ⟨ceiling,?_,h⟩
  rw [base]
  refine ⟨ok,?_,?_⟩
  · rintro y _ ⟨_,_,rfl⟩
    exact Filing.high OutD endDate 8 500 y
  rintro y _ z _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ eq
  exact congrArg ceiling eq

theorem finite_iff (qs : List Ask) :
    staged t part objected intact yes seq x gap f (fun y n => (y,n) ∈ qs) ↔
      ∃ pick : Pick, together t part objected intact yes seq x gap (rows qs pick) ∧
        ∀ q ∈ qs, reports f q (pick (key q.1)) := by
  rw [staged_iff]
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨ceiling,?_,fun q hq => h q.1 q.2 hq⟩
    rw [together_iff,compatible_iff]
    exact ⟨ok,fun q _ => Filing.high OutD endDate 8 500 q.1⟩
  rintro ⟨pick,ok,h⟩
  rw [together_iff,compatible_iff] at ok
  refine ⟨ok.1,?_⟩
  intro y n mem
  exact ⟨(h _ mem).1,Nat.le_trans (h _ mem).2 (ok.2 _ mem).2⟩

end Obligations.Audit.BookDiagnosis.Positive
