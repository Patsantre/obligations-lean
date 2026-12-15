import Audit.BookCoercionRegistry
import Audit.BookRepairComplete
namespace Obligations.Audit.BookRepairDefault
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
local notation "U" => combineSource J (workBlock String) (workApart groupCase) Y (workSource repair)

local notation "E" => exchangeBundle groupCase
local notation "O" => combineSource Z (exchangeBlock String) (exchangeApart groupCase) U (exchangeSource returned)
local notation "K" => tillBundle groupCase counter
local notation "C" => combineSource E (tillBlock counter) (tillApart groupCase counter) O (tillSource counter)

open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "F" => finish part objected intact yes seq

variable (delta : Int)
set_option quotPrecheck false
set_option maxHeartbeats 7500000
local notation "Other" => source groupCase Y returned counter hypotheticalRepair
local notation "V" => Block.values K
local notation "Work" => fun x : V => fun i : WorkKey => x (.inl (.inl (.inr i)))
local notation "TillView" => fun x : V => fun i : TillKey => x (.inr i)
local notation "TermsD" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited

theorem paired105 :
    (wholeCase part objected intact yes seq delta ∧
     BookCoercion.plan .hypotheticalOrder part objected intact yes seq delta ∧
     ∃ (a h : V) (z : FinalAnswers String),
       Block.solved TermsD sarbash K C a ∧ Block.solved TermsD sarbash K Other h ∧
       BookCoercion.checkedWork .author ((Work) a) ∧
       BookCoercion.checkedWork .hypotheticalOrder ((Work) h) ∧
       (∀ i, a i ≠ h i ↔ i = .inl (.inl (.inr .court)) ∨ i = .inl (.inl (.inr .retained))) ∧
       finalSolved F TermsD sarbash z ∧ finalLaw F sarbash z ∧
       finalBalance F counter ((Work) a) ((TillView) a) z ∧
       finalBalance F counter ((Work) h) ((TillView) h) z ∧
       ∀ other, finalSolved F TermsD sarbash other → finalReport F other = finalReport F z) ↔
     0 ≤ delta ∧ delta ≤ 30 := by
  constructor
  · exact fun b => (wholeCase_exact ..).mp b.1
  rintro ⟨low,high⟩
  obtain ⟨works,a,z,sol,fin,law,bal,unique⟩ :=
    ChargeTests.checked_balances part objected intact yes seq delta low high
  obtain ⟨h,hs,e⟩ := (throughTill TermsD sarbash groupCase Y returned counter).1 a sol
  have hyp := (BookCoercion.plan_exact .hypotheticalOrder part objected intact yes seq delta).mpr ⟨low,high⟩
  have extra : (Work) a .extra = (Work) h .extra :=
    Classical.byContradiction fun ne => by
      have bad := (e (.inl (.inl (.inr .extra)))).mp ne
      cases bad <;> contradiction
  have payer : (TillView) a .payer = (TillView) h .payer :=
    Classical.byContradiction fun ne => (e (.inr .payer)).mp ne
  refine ⟨works,hyp,a,h,z,sol,hs,
    BookCoercion.amounts_exact .author _ (fun i => sol (.inl (.inl (.inr i)))),
    BookCoercion.amounts_exact .hypotheticalOrder _ (fun i => hs (.inl (.inl (.inr i)))),
    ?_,fin,law,bal,?_,unique⟩
  · rintro (((i|i)|i)|i) <;> rw [e] <;> simp [onLeft,onRight,changed]
  · unfold finalBalance at bal ⊢
    simp only [← extra,← payer]
    exact bal

end Obligations.Audit.BookRepairDefault
