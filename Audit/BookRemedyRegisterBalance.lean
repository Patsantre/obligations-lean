import Audit.BookRemedyRegisterPlan
import Audit.BookRemedyRegisterAccount
namespace Obligations.Audit.BookRemedyRegister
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

local notation "TermsD" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "V" => Block.values K
local notation "Work" => fun x : V => fun i : WorkKey => x (.inl (.inl (.inr i)))
local notation "Cash" => fun x : V => fun i : TillKey => x (.inr i)

def project (x : bundle.values) (a : V) : V
  | .inr i => x (.inr i)
  | .inl (.inr i) => x (.inl (.inr i))
  | .inl (.inl (.inl i)) => x (.inl (.inl (.inl i)))
  | .inl (.inl (.inr i)) => restore (view x) ((Work) a) i

def compatible (x : bundle.values) :=
  ∃ (a : V) (z : FinalAnswers String), Block.solved TermsD sarbash K C a ∧
    project x a = a ∧ finalSolved F TermsD sarbash z ∧ finalLaw F sarbash z ∧
    finalBalance F counter ((Work) (project x a)) ((Cash) (project x a)) z ∧
    (view x .court = (0 : Nat)) ∧
    (∀ act, ¬ (view x .retained).2 ("К","Д",act)) ∧
    (view x .expense).additionalCost = 11 ∧ (view x .extra).1.primary = 5 ∧
    (view x .extra).1.againstAdditional = 4 ∧ (view x .priority).claims.total = 13

theorem sameData (ns : Mail) (x : bundle.values) (sol : bundle.solved TermsD sarbash (rows ns) x)
    (low : 0 ≤ delta) (high : delta ≤ 30) :
    compatible part objected intact yes seq x := by
  obtain ⟨_,a,z,ha,hz,law,bal,_⟩ :=
    ChargeTests.checked_balances part objected intact yes seq delta low high
  have hw : Block.solved TermsD sarbash (workBlock String) (workSource repair) ((Work) a) :=
    fun i => ha (.inl (.inl (.inr i)))
  have old := oldSolved ns TermsD sarbash _ _ (solved ns x sol) hw
  have fresh : bundle.solved TermsD sarbash (rows ns) x := sol
  have eq : project x a = a := by
    funext i
    rcases i with (((i|i)|i)|i)
    · exact Block.cell_unique TermsD sarbash bundle (rows ns) (valid ns) (.inl (.inl (.inl i)))
        (sol (.inl (.inl (.inl i)))) (ha (.inl (.inl (.inl i))))
    · exact congrFun ((read ns TermsD sarbash _ (solved ns x fresh)).2.2.2 _ hw) i
    · exact Block.cell_unique TermsD sarbash bundle (rows ns) (valid ns) (.inl (.inr i))
        (sol (.inl (.inr i))) (ha (.inl (.inr i)))
    exact Block.cell_unique TermsD sarbash bundle (rows ns) (valid ns) (.inr i) (sol (.inr i)) (ha (.inr i))
  have costs := BookCoercion.amounts_exact .author _ old
  refine ⟨a,z,ha,eq,hz,law,by rw [eq]; exact bal,costs.1,?_,costs.2.2.1,
    costs.2.2.2.1,costs.2.2.2.2.1,costs.2.2.2.2.2.1⟩
  intro act held
  cases ((costs.2.1 act).mp held).2

end Obligations.Audit.BookRemedyRegister
