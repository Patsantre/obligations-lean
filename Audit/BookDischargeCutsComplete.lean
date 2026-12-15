import Audit.BookDischargeCutsRepair
namespace Obligations.Audit.BookDischargeCuts
open Surety
open Surety.Deadline Surety.Change
open BookDischarge (jan feb dates succession_cases)
open BookChoiceGroups BookPriorityClaim BookCreditorCuts BookDepositCuts
open BookAccessoryCuts BookForfeit Penalty
open Security BookSynallagma PerformanceTerm
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192
set_option quotPrecheck false


def bond := BookSuretyCuts.contract true true 2
def sample := BookWarningCuts.pair bond 1 1 0 20 15 BookWarningCuts.verified
def regular : Facts Nat Nat := {signed := origin}
def lapse : Facts Nat Nat := {regular with duration := .fixed ⟨1,1,15,by decide⟩}
def notice (n : Nat) (proc : Procedure := .ordinary .court) : Submission Nat Nat :=
  ⟨1,100,0,2,1,.principal,.all n,15,proc,none⟩
def full := {lapse with filings := [notice 20]}
def incomplete := {lapse with filings := [notice 15]}
def pending := {lapse with filings := [notice 20 (.paymentOrder ⟨true,20,none,.effective⟩)]}
def rejected := {regular with refusals := [⟨1,0,14,15,.money 20 20,true,none⟩]}
def delayed : Amendment := ⟨10,⟨20,0,.fixed ⟨1,1,2,by decide⟩⟩,none,none,none,false⟩
def revised := {regular with change := some delayed}
def larger := {BookWarningCuts.verified with suretyCash := 18}
def transfer := {regular with succession := .debtTransfer (BookDischarge.transfer 7)}

variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => shared part objected intact yes seq 15 (exampleFile 6) none Bill BookChoiceGroups.single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio BookPenaltyCuts.sample (BookSuretyCuts.contract true true 2) 16 BookWarningCuts.receipts BookWarningCuts.verified

theorem examples105 :
    Sheet regular 15 ∧ Sheet full 15 ∧ Sheet revised 15 ∧ ¬ Sheet lapse 15 ∧
    ¬ Sheet incomplete 15 ∧ ¬ Sheet pending 15 ∧ ¬ Sheet rejected 15 ∧ ¬ Sheet regular 16 := by
  simp only [← decision105]
  decide

theorem snapshots :
    status regular sample.opening {} bond.loss 16 = .firm 15 ∧
    status lapse sample.opening {} bond.loss 16 = .firm 0 ∧
    status incomplete sample.opening {} bond.loss 16 = .firm 14 ∧
    status incomplete (BookChronology.first sample) {} bond.loss 16 = .firm 5 ∧
    status pending sample.opening {} bond.loss 16 = .uncertain 0 15 ∧
    status rejected sample.opening {} bond.loss 15 = .firm 0 := by decide

theorem finalDay (proc : Procedure) (d : Nat)
    (late : (Date.mk 2025 2 28 (by decide)).serial < d) :
    proc.weight (window {} jan (.dated feb) .absent) d d = .none := by
  apply noLateFiling
  rw [BookDischarge.dates.1]
  exact late

theorem transferred105 : ¬ Sheet transfer 15 := by
  intro h
  have e := BookDischarge.stays_ended _ _ _ 15 (by decide : 7 ≤ 15) succession_cases.2.2.1
  have s : ((Succession.debtTransfer (BookDischarge.transfer 7)).atDay 1 15).standing = .continues :=
    h.2.1.2
  rw [e] at s
  contradiction

def largerPair := BookWarningCuts.pair bond 1 1 0 20 15 larger

theorem mismatch105 :
    BookWarningCuts.grounded part objected intact yes seq 15 (exampleFile 6) none Bill BookChoiceGroups.single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio BookPenaltyCuts.sample (BookSuretyCuts.contract true true 2) 16 BookWarningCuts.receipts larger ∧
    ¬ shared part objected intact yes seq 15 (exampleFile 6) none Bill BookChoiceGroups.single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio BookPenaltyCuts.sample (BookSuretyCuts.contract true true 2) 16 BookWarningCuts.receipts larger regular 15 ∧
    largerPair.post = .ok (BookChronology.finish largerPair ⟨10,8,8⟩) ∧
    status regular largerPair.opening {} bond.loss 16 = .firm 15 ∧
    status regular (BookChronology.first largerPair) {} bond.loss 16 = .firm 10 ∧
    splitPayment 18 15 10 = ⟨10,8,5⟩ := by
  refine ⟨(BookWarningCuts.grounded105 part objected intact yes seq 15 (exampleFile 6) none Bill BookChoiceGroups.single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio BookPenaltyCuts.sample (BookSuretyCuts.contract true true 2) 16 BookWarningCuts.receipts larger).mp (by decide),
    fun h => ?_,rfl,rfl,rfl,rfl⟩
  have notOk : check regular largerPair bond.loss 15 20 15 = false := by decide
  have yes := (checkExact regular largerPair bond.loss 15 20 15 (by decide)).mpr h.2
  rw [notOk] at yes
  contradiction

def allEight := {larger with log := [⟨16,.creditorToSurety,8⟩]}

theorem corrected105 :
    BookWarningCuts.grounded part objected intact yes seq 15 (exampleFile 6) none Bill BookChoiceGroups.single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio BookPenaltyCuts.sample (BookSuretyCuts.contract true true 2) 16 BookWarningCuts.receipts larger ∧
    reconciles regular bond.loss largerPair 15 20 15 larger.notice larger.log 10 ∧
    BookWarningCuts.grounded part objected intact yes seq 15 (exampleFile 6) none Bill BookChoiceGroups.single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio BookPenaltyCuts.sample (BookSuretyCuts.contract true true 2) 16 BookWarningCuts.receipts allEight ∧
    ¬ reconciles regular bond.loss largerPair 15 20 15 allEight.notice allEight.log 10 := by
  refine ⟨(mismatch105 part objected intact yes seq).1,
    (correctedExact ..).mp (by decide),
    (BookWarningCuts.grounded105 part objected intact yes seq 15 (exampleFile 6) none Bill BookChoiceGroups.single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio BookPenaltyCuts.sample (BookSuretyCuts.contract true true 2) 16 BookWarningCuts.receipts allEight).mp (by decide),?_⟩
  rw [← correctedExact]
  decide

theorem boundary105 :
    Sheet regular 15 ∧ Sheet full 15 ∧ ¬ Sheet lapse 15 ∧ ¬ Sheet transfer 15 ∧
    justified regular (BookChronology.first sample) {} bond.loss 16 10 10 ∧
    (∀ paid filed, min (BookDischarge.reduce (parts (tranche revised sample.opening) 15)
      .unsecuredFirst paid).secured filed = min filed (min 20 (20-BookDischarge.total paid))) ∧
    (∀ proc : Procedure, proc.weight (window {} jan (.dated feb) .absent)
      (Date.mk 2025 3 1 (by decide)).serial (Date.mk 2025 3 1 (by decide)).serial = .none) := by
  obtain ⟨h,v,u,z,_⟩ := examples105 part objected intact yes seq
  exact ⟨h,v,z,transferred105 part objected intact yes seq,
    (principal105 part objected intact yes seq 15 (exampleFile 6) none Bill BookChoiceGroups.single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio BookPenaltyCuts.sample (BookSuretyCuts.contract true true 2) 16 BookWarningCuts.receipts BookWarningCuts.verified regular 15 h).2.1,
    priority105 part objected intact yes seq 15 (exampleFile 6) none Bill BookChoiceGroups.single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio BookPenaltyCuts.sample (BookSuretyCuts.contract true true 2) 16 BookWarningCuts.receipts BookWarningCuts.verified revised 15 u delayed (by decide) (by decide) rfl rfl,
    fun proc => finalDay proc _ (by decide)⟩

end Obligations.Audit.BookDischargeCuts
