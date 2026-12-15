import Audit.BookBandsEnvelope
namespace Obligations.Audit.BookBands
open Surety.Deadline

open Surety
namespace Cross
def terms : Terms Nat Nat := {
  id := 71, debtor := 1, creditor := 2, surety := 3, scope := .specified 51
  formation := .writtenAgreement, effectiveFrom := 0 }

def a : Submission Nat Nat :=
  ⟨51,71,2,3,1,.principal,⟨0,2⟩,6,.ordinary .mandatoryPretrialClaim,some 0⟩
def b : Submission Nat Nat :=
  ⟨51,71,2,3,1,.principal,⟨1,3⟩,8,.ordinary .court,some 0⟩

def assess (xs : List (Submission Nat Nat)) :=
  protection terms 51 1 .principal ⟨0,5⟩ ⟨.fixed,8⟩ 10 xs (some ⟨7,0⟩)

theorem second_required : assess [a] = ⟨0,0⟩ ∧ assess [b] = ⟨0,0⟩ ∧
    assess [a,b] = ⟨1,0⟩ ∧ assess [b,a] = ⟨1,0⟩ := ⟨rfl,rfl,rfl,rfl⟩

theorem fails : ¬ upper (assess [a,b]) ≤ upper (assess [a]) + upper (assess [b]) := by
  rw [second_required.2.2.1,second_required.1,second_required.2.1]
  decide
end Cross

end Obligations.Audit.BookBands
