import Audit.ArchiveChangeReview
import Audit.ArchiveRevisionTests

namespace Obligations.Audit.ArchiveChangeTests
open ArchiveCalendar ArchiveChanges ArchivePeriods ArchiveChangeReview
open ArchiveDecision CourtArchiveRealization CourtAwardParagraphs
open ArchiveRevisionTests (first second third date report)

abbrev Event := Entry String String
def base := ArchiveRevisionTests.source
def original := full first
def adjust : Event := ⟨"II",some "I",.partialAward 6 20 second.doc⟩
def cancel : Event := ⟨"III",some "II",.vacate ⟨5,1⟩⟩
def again : Event := ⟨"IV",some "III",.award {third.doc with known := ⟨6,0⟩}⟩
def last : Event := ⟨"V",some "IV",.vacate ⟨7,0⟩⟩
def events := [last,again,cancel,adjust,original]

def after (tick n : Nat) : Detail := ⟨{date 5 tick with total := n},some n,some 0⟩
def sample := [report 4 0 16,report 5 0 26,after 1 21,after 2 21,report 6 0 16,report 7 0 29]

theorem trace :
    chain base events = true ∧
    current (view base events (date 5 0)) (date 5 0) = some (.interval 30 30) ∧
    current (view base events (date 5 1)) (date 5 1) = some (.interval 12 39) ∧
    current (view base events (date 6 0)) (date 6 0) = some (.interval 18 18) ∧
    current (view base events (date 7 0)) (date 7 0) = some (.interval 12 39) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem audit_cases :
    audit base events sample = .consistent ∧
    options base events sample (some "III") = [25] ∧
    options base events sample (some "V") = [33] ∧
    audit base events [after 1 21] = .consistent ∧
    audit base events [after 2 22] = .consistent ∧
    audit base events [after 1 21,after 2 22] = .conflict ∧
    audit base events [after 1 0] = .conflict ∧
    audit (ArchiveDecisionTests.tiny .bookGap) [] [⟨ArchiveDecisionTests.early,none,none⟩] = .unresolved :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem realizable : Joint base events (dates sample) (claims sample) :=
  ((consistent_iff ..).mp audit_cases.1).2.2

theorem incompatible :
    let xs := [after 1 21,after 2 22]
    ¬Joint base events (dates xs) (claims xs) :=
  ((conflict_iff ..).mp audit_cases.2.2.2.2.2.1).2.2

theorem invalid_cases :
    audit base [{adjust with change := .partialAward 6 19 second.doc},original] [] = .invalid ∧
    audit base [{adjust with change := .partialAward 16 30 second.doc},original] [] = .invalid ∧
    audit base [{adjust with change := .partialAward 0 14 second.doc},original] [] = .invalid ∧
    audit base [{cancel with previous := none}] [] = .invalid ∧
    audit base [{last with previous := some "III"},cancel,adjust,original] [] = .invalid ∧
    audit base [{again with change := .partialAward 2 4 {third.doc with known := ⟨6,0⟩}},
      cancel,adjust,original] [] = .invalid :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem after_cancel (n : Option Nat) :
    (∃ o, Realizes base events (dates sample) o ∧ (o (some "III")).choice = n) ↔
      ∃ v, n = some v ∧ 12 ≤ v ∧ v ≤ 39 := by
  have ok := ((consistent_iff ..).mp audit_cases.1).1
  have range : (courtRange base.hearing).admits n ↔ ∃ v, n = some v ∧ 12 ≤ v ∧ v ≤ 39 := by
    change (CourtAwardRange.Awards.interval 12 39).admits n ↔ _
    cases n <;> simp [CourtAwardRange.Awards.admits]
  rw [← range]
  constructor
  · rintro ⟨o,w,rfl⟩
    exact (w ⟨after 1 21,by simp [sample]⟩).1
  · exact free_period _ _ _ ok (some "III") rfl _

end Obligations.Audit.ArchiveChangeTests
