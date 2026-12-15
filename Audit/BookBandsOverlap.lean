import Audit.BookBandsCoverage
import Audit.BookChronologyTests
namespace Obligations.Audit.BookBands
open Surety.Deadline

open Surety BookChronology BookChronology.Tests
namespace Overlap

def action (d : Moment) (x y : Nat) : Submission Nat String :=
  ⟨51,71,"банк","поручитель",1,.principal,⟨80+x,80+y⟩,d.day,.ordinary .court,some d.withinDay⟩

def brief (f : Submission Nat String) :=
  [suit ⟨f.filedOn,f.withinDay.getD 0⟩ (f.portion.past - f.portion.first)]

def exactPart (xs : List (Submission Nat String)) :=
  protection file.terms 51 1 .principal ⟨80,100⟩ ⟨.fixed,13⟩ 13 xs (some cut)

def bounds (xs : List (Submission Nat String)) := summaryOf out cut 13 (xs.bind brief)

def pair := [action ⟨10,0⟩ 0 12,action ⟨10,0⟩ 8 20]

theorem strict : exactPart pair = ⟨20,0⟩ ∧ lo 20 (bounds pair) = 12 ∧
    hi 20 (bounds pair) = 20 := ⟨rfl,rfl,rfl⟩

theorem order : exactPart [action ⟨12,0⟩ 0 12] = ⟨12,0⟩ ∧
    exactPart [action cut 0 12] = ⟨0,12⟩ ∧
    exactPart [action ⟨12,2⟩ 0 12] = ⟨0,0⟩ := ⟨rfl,rfl,rfl⟩
end Overlap

end Obligations.Audit.BookBands
