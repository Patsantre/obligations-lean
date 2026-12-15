import Audit.BookWarningCutsShared
namespace Obligations.Audit.BookWarningCuts
open Surety
open BookWarning (exampleNotice Transfer absent twice posted_twice)
open BookChoiceGroups BookPriorityClaim BookCreditorCuts BookDepositCuts
open BookAccessoryCuts BookForfeit Penalty
open Security BookSynallagma PerformanceTerm
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192
set_option quotPrecheck false


def receipts : BookSubrogCuts.Report Nat := ⟨4,10,12,10,11,⟨3,10,0⟩,1⟩
def notice : ObjectionNotice := {exampleNotice with lastOpportunity := 15, ordered := by decide}
def exampleLog : List Transfer :=
  [⟨16,.debtorToSurety,3⟩,⟨17,.creditorToDebtor,2⟩,⟨18,.debtorToSurety,2⟩]
def file : File := ⟨10,15,10,absent,exampleLog,⟨.suspendedPrice 14,notice⟩,10,6,none⟩
def sent : File :=
  {file with defence := ⟨.suspendedPrice 14,{notice with evidenceSent := .received 15}⟩,main := 6}
def late : File :=
  {file with defence := ⟨.suspendedPrice 14,{notice with evidenceSent := .received 16}⟩}

variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => shared part objected intact yes seq 15 (exampleFile 6) none Bill BookChoiceGroups.single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio BookPenaltyCuts.sample (BookSuretyCuts.contract true true 2) 16 receipts

theorem examples105 :
    Sheet file ∧ Sheet sent ∧ Sheet late ∧
    ¬ Sheet {file with log := exampleLog ++ [⟨19,.creditorToSurety,1⟩]} ∧
    ¬ Sheet {file with notice := {absent with delivery := .received 16,beforeOnSameDay := true}} ∧
    ¬ Sheet {file with log := [⟨16,.debtorToSurety,6⟩]} ∧
    Sheet {file with log := [⟨16,.creditorToSurety,5⟩]} := by
  simp only [← decision105]
  decide

def reference := twice BookAccessory.base

theorem fullRefund :
    settled reference (BookChronology.finish reference ⟨0,290,290⟩) absent 3
      [⟨3,.creditorToSurety,290⟩] ∧
    ¬ settled reference (BookChronology.finish reference ⟨0,290,290⟩) absent 3
      [⟨3,.creditorToSurety,291⟩] := by
  have h := refundExact reference (BookChronology.finish reference ⟨0,290,290⟩) absent 3
  exact ⟨(h _ posted_twice).mp (by decide),fun x => (by decide : false ≠ true)
    ((h _ posted_twice).mpr x)⟩

def verified : File := {file with defence := ⟨.suspendedPrice 0,notice⟩, alternative := 10}
local notation "Ground" => grounded part objected intact yes seq 15 (exampleFile 6) none Bill BookChoiceGroups.single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio BookPenaltyCuts.sample (BookSuretyCuts.contract true true 2) 16 receipts

theorem sale105 :
    Ground verified ∧ ¬ Ground file ∧ ¬ Ground sent ∧
    ¬ Ground {verified with log := [⟨16,.debtorToSurety,6⟩]} ∧
    Ground {verified with log := [⟨16,.creditorToSurety,5⟩]} := by
  simp only [← grounded105]
  decide

theorem boundary105 :
    Ground verified ∧ ¬ Ground file ∧
    Sheet file ∧ Sheet sent ∧ Sheet late ∧ BookWarning.fork notice ∧
    ¬ Sheet {file with log := [⟨16,.debtorToSurety,6⟩]} ∧
    settled reference (BookChronology.finish reference ⟨0,290,290⟩) absent 3
      [⟨3,.creditorToSurety,290⟩] := by
  obtain ⟨h,v,w,_,_,z,_⟩ := examples105 part objected intact yes seq
  obtain ⟨_,_,diff,_⟩ := payment105 part objected intact yes seq 15 (exampleFile 6) none Bill BookChoiceGroups.single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio BookPenaltyCuts.sample (BookSuretyCuts.contract true true 2) 16 receipts file h
  obtain ⟨u,q,_⟩ := sale105 part objected intact yes seq
  exact ⟨u,q,h,v,w,diff (by decide),z,fullRefund.1⟩

end Obligations.Audit.BookWarningCuts
