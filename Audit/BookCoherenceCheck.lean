import Audit.BookCoherenceCriteria
namespace Obligations.Audit.BookFill.Origin
open Consistency Composition BookReadings
variable {Party : Type} [DecidableEq Party] (q : BookSanctions.Case String Party)
  (bank : BookBankGap.Case)

def acceptsAward (x : Option Nat) : CourtAwardRange.Awards → Bool
  | .openMinimum => x.isNone
  | .interval first last => match x with
    | none => false
    | some n => decide (first ≤ n ∧ n ≤ last)

def check105 (x : Option Nat) (gap : Option Int) :=
  match BookSanctions.domain q with
  | .error _ => false
  | .ok awards => acceptsAward x awards && bankOK bank gap

theorem check_exact (ok : BookSanctions.valid q) (x : Option Nat) (gap : Option Int) :
    check105 q bank x gap = true ↔ BookSanctions.allowed q x ∧ bankOK bank gap = true := by
  obtain ⟨b,e,h⟩ := BookSanctions.domain_exact q ok
  rw [check105,e,h]
  cases b <;> cases x <;> simp [acceptsAward,CourtAwardRange.Awards.admits]

theorem check_choice (ok : BookSanctions.valid q) (wish : Option Nat) (gap : Option Int) :
    check105 q bank (Events.decideAmount q wish) gap = bankOK bank gap := by
  have h := (Events.selection q ok wish).1
  have iff := (check_exact q bank ok (Events.decideAmount q wish) gap).trans (and_iff_right h)
  exact Bool.eq_iff_iff.mpr iff

theorem check_preserves (ok : BookSanctions.valid q) (x : Option Nat) (gap : Option Int)
    (test : check105 q bank x gap = true) : Events.decideAmount q x = x :=
  (Events.selection q ok x).2 ((check_exact q bank ok x gap).mp test).1

end Obligations.Audit.BookFill.Origin
