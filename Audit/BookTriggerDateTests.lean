import Audit.BookTriggerDateCommon
namespace Obligations.Audit.BookTriggerDate
open ClaimTransfer
variable {K P : Type}
open Future
open Surety (Moment)

theorem unique (a : Moment) (xs : List Row) (x : Row) (m : x ∈ xs)
    (delay : expected a a x ≠ x.observed) (t : Moment) (h : fits a t xs) :
    t = x.observed := by
  rcases alternative a t x with e|e
  · exact e.symm.trans (h x m)
  exact False.elim (delay (e.symm.trans (h x m)))

def row (x y : Nat) : Row := ⟨⟨x,0⟩,⟨y,0⟩⟩
def data (b : Nat) := [row 4 7,row 5 b,row 9 9]

theorem shared : solutions ⟨1,0⟩ (data 7) = [⟨7,0⟩,⟨7,0⟩] := by rfl
theorem incompatible : ¬ ∃ t, fits ⟨1,0⟩ t (data 8) := by
  intro h
  obtain ⟨t,m⟩ := (exact ..).mpr h
  have e : solutions ⟨1,0⟩ (data 8) = [] := rfl
  rw [e] at m
  cases m

theorem delayedEvidence :
    let reg : Register Nat := {completeThrough := ⟨12,0⟩, designations := [⟨1,2,3,⟨6,0⟩,⟨10,0⟩⟩]}
    reg.identifies 1 3 (.register 2) ⟨7,0⟩ ⟨8,0⟩ = .error .identityEvidence ∧
    reg.identifies 1 3 (.register 2) ⟨7,0⟩ ⟨11,0⟩ = .ok true ∧
    reg.identifies 1 3 (.register 2) ⟨5,0⟩ ⟨11,0⟩ = .error .identityEvidence := by
  repeat' first | rfl | apply And.intro

end Obligations.Audit.BookTriggerDate
