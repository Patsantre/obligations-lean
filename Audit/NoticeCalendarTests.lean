import Audit.NoticeDiagnosis
import Audit.NoticeHistory
import Audit.NoticeScenarioTests

namespace Obligations.Audit.NoticeCalendarTests
open NoticeCalendar NoticeScenarioTests ThirdPartyTitleTests NoticeScenarios
open Surety (Moment)

def dossier : Case Nat Nat String Unit :=
  ⟨[(7,letter .unproved),(8,secondLetter)],chain,{},⟨15,0⟩⟩

def grid : List Moment := [⟨11,2⟩,⟨13,0⟩]

def payee (day : Nat) (who : String) : Probe Nat String :=
  ⟨⟨day,0⟩,fun o => o.advice.notifiedPayee == who⟩

def timing (cut date : Moment) (answer : Bool) : Probe Nat String :=
  ⟨cut,fun o => (o.dates.admits date).toOption == some answer⟩

def count (qs : List (Probe Nat String)) := (search dossier grid qs).map List.length

def early := payee 12 "плательщик"
def late := payee 14 "продавец"
def fund := payee 14 "фонд"
def kept := timing ⟨14,0⟩ ⟨12,0⟩ true
def lost := timing ⟨14,0⟩ ⟨12,0⟩ false

theorem separate_cuts :
    count [] = some 6 ∧ count [early] = some 2 ∧ count [late] = some 1 ∧
      count [early,late] = some 0 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem across_paragraphs :
    count [kept] = some 4 ∧ count [early,kept] = some 0 ∧
      count [fund,kept] = some 2 ∧ count [early,fund,lost] = some 1 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem one_history :
    search dossier grid [early,fund,lost] = some
      [[letter (.received ⟨11,2⟩),{secondLetter with delivery := .received ⟨13,0⟩}]] := by
  rfl

theorem no_witness :
    ¬ ∃ last, Resolves dossier.through grid (NoticeCopies.letters dossier.copies) last ∧
      Fits dossier last early ∧ Fits dossier last late := by
  rintro ⟨last,h,l,r⟩
  have clean : Clean dossier := ⟨rfl,(EvidenceCopies.check_exact _).mp (by decide)⟩
  have hit := (result dossier grid [early,late] last).mpr
    ⟨clean,h,by simp [l,r]⟩
  have empty : search dossier grid [early,late] = some [] := rfl
  simp [empty] at hit

theorem boundary :
    count [early,timing ⟨14,0⟩ ⟨11,2⟩ true] = some 2 ∧
    count [early,timing ⟨14,0⟩ ⟨11,3⟩ true] = some 0 ∧
    count [early,payee 16 "фонд"] = some 0 := by
  exact ⟨rfl,rfl,rfl⟩

open NoticeDiagnosis

def firstView : Observation String := ⟨⟨12,0⟩,.payee "плательщик"⟩
def laterView : Observation String := ⟨⟨14,0⟩,.payee "продавец"⟩
def incomplete : Observation String := ⟨⟨16,0⟩,.payee "фонд"⟩

theorem verdicts :
    diagnose dossier grid [firstView,laterView] = .incompatible ∧
    diagnose dossier grid [firstView,⟨⟨14,0⟩,.timing ⟨12,0⟩ true⟩] = .incompatible ∧
    diagnose dossier grid [firstView,⟨⟨14,0⟩,.timing ⟨12,0⟩ false⟩] = .compatible ∧
    diagnose dossier grid [firstView,incomplete] = .unresolved ∧
    diagnose (D := Nat) {dossier with copies := []} grid [] = .wrongFile ∧
    diagnose {dossier with copies := [(7,letter .unproved),(7,secondLetter)]} grid [] =
      .inconsistentCopies := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def premature : Case Nat Nat String Unit :=
  let n := letter (.received ⟨10,0⟩)
  {dossier with copies := [(7,n)],series := replaceLetters chain [n]}

theorem gap :
    inspect premature [letter (.received ⟨10,0⟩)] firstView = .gap (.transfer .chronology) ∧
    diagnose premature grid [firstView] = .unresolved := by
  exact ⟨rfl,rfl⟩

end Obligations.Audit.NoticeCalendarTests
