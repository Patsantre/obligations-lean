import Audit.BookBandsDecision
import Audit.BookBandsOverlap
namespace Obligations.Audit.BookBands
open Surety.Deadline

open Surety BookChronology BookChronology.Tests Overlap
namespace MixedCase

def claim : Submission Nat String :=
  {action ⟨7,0⟩ 0 12 with procedure := .ordinary .mandatoryPretrialClaim}
def court := action ⟨13,0⟩ 8 20

def original (f : Submission Nat String) : Lawsuits Nat String :=
  match f.procedure with
  | .ordinary r => [⟨f.debt,f.undertaking,f.claimant,f.respondent,
      ⟨f.filedOn,f.withinDay.getD 0⟩,r,f.portion.past - f.portion.first⟩]
  | _ => []

def onlyCourt (f : Submission Nat String) :=
  match f.procedure with
  | .ordinary .court => original f
  | _ => []

def test (xs : List (Submission Nat String)) :=
  verify file.terms 51 1 .principal ⟨.fixed,13⟩ 14 cut xs ⟨80,100⟩ out 20

theorem singletons : test [claim] onlyCourt = true ∧ test [court] onlyCourt = true :=
  ⟨rfl,rfl⟩

theorem mismatch : test [claim,court] onlyCourt = false ∧
    protection file.terms 51 1 .principal ⟨80,100⟩ ⟨.fixed,13⟩ 14 [claim,court] (some cut) = ⟨4,0⟩ ∧
    hi 20 (summaryOf out cut 14 ([claim,court].bind onlyCourt)) = 0 := ⟨rfl,rfl,rfl⟩

theorem retained (ys : List (Submission Nat String)) (h : ∀ a ∈ ys, a ∈ [claim,court]) :
    sound file.terms 51 1 .principal ⟨.fixed,13⟩ 14 cut ys ⟨80,100⟩ out 20 original :=
  (verified file.terms 51 1 .principal ⟨.fixed,13⟩ 14 cut [claim,court] ⟨80,100⟩ out 20 original).mp
    (by rfl) ys h

end MixedCase

end Obligations.Audit.BookBands
