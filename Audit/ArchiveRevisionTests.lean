import Audit.ArchiveRetrospective
import Audit.ArchiveRevisionReview

namespace Obligations.Audit.ArchiveRevisionTests
open ArchiveCalendar ArchiveRevisions ArchiveDecision ArchiveDecisionTests ArchiveRevisionReview
open ArchiveTimeline CourtArchiveRealization CourtAwardParagraphs CourtAwardHistory.Examples

abbrev Ruling := Act String String

def source : Dossier := {ordinary with file := {ordinary.file with penalty := none}}
def first : Ruling :=
  ⟨"I",none,⟨hearing.ref,"рубль",.offset,⟨40,40,16⟩,⟨1,0⟩,⟨4,0⟩⟩⟩
def second : Ruling :=
  ⟨"II",some "I",{first.doc with decision := ⟨40,40,30⟩,known := ⟨5,0⟩}⟩
def third : Ruling :=
  ⟨"III",some "II",{first.doc with decision := ⟨40,40,18⟩,known := ⟨5,1⟩}⟩

def acts := [third,second,first]
def date (day tick : Nat) : Observation := ⟨⟨4,0⟩,⟨day,tick⟩,0⟩
def report (day tick total : Nat) : Detail := ⟨{date day tick with total},none,none⟩
def reports (x y z : Nat) := [report 4 0 x,report 5 0 y,report 5 1 z]

theorem chronology :
    chain source acts = true ∧ key ⟨3,0⟩ acts = none ∧ key ⟨4,0⟩ acts = some "I" ∧
    key ⟨5,0⟩ acts = some "II" ∧ key ⟨5,1⟩ acts = some "III" ∧
    current (archive source acts early) early = some (.interval 12 39) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem audit_cases :
    audit source acts (reports 16 26 16) = .consistent (some 12) ∧
    audit source acts (reports 16 16 16) = .conflict ∧
    audit source acts (reports 16 30 18) = .conflict ∧
    audit source acts (⟨early,none,some 4⟩ :: reports 16 26 16) = .consistent (some 16) ∧
    audit source acts (⟨early,none,some 3⟩ :: reports 16 26 16) = .consistent (some 17) ∧
    audit source acts (⟨early,none,some 4⟩ :: ⟨early,none,some 3⟩ :: reports 16 26 16) = .conflict :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem malformed :
    audit source [third,first] [report 5 1 16] = .invalid ∧
    audit source [{second with id := "I"},first] [] = .invalid ∧
    audit source [{third with replaces := some "I"},second,first] [] = .invalid ∧
    audit source [{second with doc := {second.doc with known := first.doc.known}},first] [] = .invalid ∧
    audit source [{first with doc := {first.doc with currency := "доллар"}}] [] = .invalid ∧
    audit source [{first with doc := {first.doc with decision := ⟨40,40,41⟩}}] [] = .invalid ∧
    audit ordinary acts [] = .invalid ∧ checked source [third,first] later = true ∧
    audit (tiny .bookGap) [] [⟨early,none,none⟩] = .unresolved :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def sample : Option Bool → Observation
  | none => date 4 0
  | some false => date 5 0
  | some true => date 5 1

def amounts (x y z : Nat) : Option Bool → ArchiveStatements.Claim
  | none => ArchiveStatements.amountsDue x none none
  | some false => ArchiveStatements.amountsDue y none none
  | some true => ArchiveStatements.amountsDue z none none

theorem prepared : Ready source acts sample := by
  refine ⟨rfl,rfl,?_⟩
  intro t
  apply (ArchiveInputs.check_iff ..).mp
  cases t with
  | none => rfl
  | some b => cases b <;> rfl

theorem classification (x y z : Nat) :
    Joint source acts sample (amounts x y z) ↔ x = 16 ∧ y = 26 ∧ z = 16 := by
  rw [ArchiveTimeline.exact _ _ _ _ prepared]
  have firstEq (n) : Agrees source acts sample (amounts x y z) n none ↔ x = 16 := by
    change ArchiveStatements.amountsDue x none none (some 16) (some (16,0)) ↔ x = 16
    simp [ArchiveStatements.amountsDue,and_assoc,eq_comm]
  have secondEq (n) : Agrees source acts sample (amounts x y z) n (some false) ↔ y = 26 := by
    change ArchiveStatements.amountsDue y none none (some 30) (some (26,0)) ↔ y = 26
    simp [ArchiveStatements.amountsDue,and_assoc,eq_comm]
  have thirdEq (n) : Agrees source acts sample (amounts x y z) n (some true) ↔ z = 16 := by
    change ArchiveStatements.amountsDue z none none (some 18) (some (16,0)) ↔ z = 16
    simp [ArchiveStatements.amountsDue,and_assoc,eq_comm]
  constructor
  · rintro ⟨n,_,h⟩
    exact ⟨(firstEq n).mp (h _),(secondEq n).mp (h _),(thirdEq n).mp (h _)⟩
  · rintro ⟨a,b,c⟩
    refine ⟨_,(ArchiveStatements.covers ..).mpr (initial_ok source),?_⟩
    intro t
    cases t with
    | none => exact (firstEq _).mpr a
    | some v => cases v
                · exact (secondEq _).mpr b
                · exact (thirdEq _).mpr c

def earlyRow (n : Nat) : List Detail := ⟨early,none,some n⟩ :: reports 16 26 16

theorem different :
    ArchiveRetrospective.audit source acts (earlyRow 4) = .consistent (some 16) ∧
    ArchiveRetrospective.audit source acts (earlyRow 3) = .conflict ∧
    audit source acts (earlyRow 3) = .consistent (some 17) := ⟨rfl,rfl,rfl⟩

theorem separation :
    Joint source acts (ArchiveRevisionReview.dates (earlyRow 3)) (claims (earlyRow 3)) ∧
    ¬ArchiveRetrospective.Joint source acts (ArchiveRevisionReview.dates (earlyRow 3))
      (claims (earlyRow 3)) := by
  obtain ⟨ok,w,h⟩ := consistent source acts (earlyRow 3) (some 17) different.2.2
  refine ⟨⟨_,w,h⟩,fun j => ?_⟩
  have wrong := (ArchiveRetrospective.accepted source acts (earlyRow 3)).mpr
    ⟨ok,by decide,j⟩
  rw [different.2.1] at wrong
  contradiction

end Obligations.Audit.ArchiveRevisionTests
