import Audit.ActFundingTests
import Audit.ActFundingAudit

namespace Obligations.Audit.ActFundingTests
open Consistency Composition ActPaymentModel ActFunding ArchiveChangeTests ArchiveCalendar
open CourtArchiveRealization Damages
open ArchiveDecisionTests (early later)

def both := [false,true]

def duplicate : Transfer :=
  {wire with id := "другой",parts := [⟨2,row true⟩]}

def earlier : Case String String Bool Unit :=
  ⟨⟨src,fun _ => [],fun _ _ => early⟩,⟨4,0⟩,⟨4,0⟩,()⟩

def late : Transfer :=
  {duplicate with known := ⟨5,0⟩,parts := [⟨2,{row true with known := ⟨5,0⟩}⟩]}

theorem duplicate_hidden :
    check route earlier [wire,duplicate] = true ∧
    balanced route earlier [wire,duplicate] true () = true ∧
    clean route earlier [wire,duplicate] = false ∧
    audit route earlier [wire,duplicate] both [()] = false ∧
    audit route earlier [wire,late] both [()] = true :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem audit_cases :
    audit route pair [wire] both both = true ∧
    audit route pair [{wire with amount := 9}] both both = false ∧
    audit route pair [] both both = false ∧
    audit route pair [wire,wire] both both = false ∧
    audit route pair [{wire with parts := [⟨2,row true⟩,⟨0,row false⟩]}] both both = true :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem certified :
    ∃ out, Witness (ActFunding.model route [wire] Bool) pair out ∧
      ReturnCapacity.sum (inUnit pair "рубль" (spent (fun _ => true) out))
        (casesOf route [1,2,0,1]) ≤ 10 := by
  have full : ∀ b, b ∈ both := by intro b; cases b <;> simp [both]
  obtain ⟨out,w⟩ := accepted route pair [wire] both both full full audit_cases.1
  exact ⟨out,w,total route [wire] pair out w [1,2,0,1] (fun _ => true) "рубль"⟩

def inconsistent (j : Nat) (_ : Bool) : ArchiveStatements.Claim :=
  fun x _ => (j = 1 → x = some 12) ∧ (j = 2 → x = some 13)

theorem one_choice (out : Answers String Bool Bool) :
    ¬reports route pair inconsistent out := by
  intro h
  have a := (h 1 true).1 rfl
  have b := (h 2 true).2 rfl
  change (result pair true true out).choice = some 12 at a
  change (result pair true true out).choice = some 13 at b
  have impossible := a.symm.trans b
  contradiction

end Obligations.Audit.ActFundingTests
