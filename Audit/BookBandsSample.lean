import Audit.BookBandsCalendar
namespace Obligations.Audit.BookBands
open Surety.Deadline

open Surety Lifecycle
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
  (t : Terms Id Party) (key : Id) (tr : Nat) (part : Component)
  (u : Band) (w : Window) (day : Nat) (xs : List (Submission Id Party)) (cut : Option Moment)
  (a : Nat → Bool)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (l : Loan Id Party)
def dates := day :: l.filings.map Submission.filedOn
def sampled (d : Nat) := decide (d ∈ dates day l) && l.terms.activeOn d
def restrictLoan := replaceActive (sampled day l) l

theorem on_record (d : Nat) (m : d ∈ dates day l) :
    sampled day l d = l.terms.activeOn d := by simp [sampled,m]

theorem restrict_exact (d : DemandFacts) (hearing : Option (Hearing Id Party)) (loss : Option (Id × Impairment)) :
    (restrictLoan day l).claims day d hearing loss = l.claims day d hearing loss := by
  refine claims_active _ _ _ ?_ (on_record day l day (by simp [dates])) _ _ _
  intro f h
  apply on_record
  apply List.mem_cons_of_mem
  exact List.mem_map_of_mem _ h

theorem samples_suffice (agree : ∀ i ∈ dates day l, a i = l.terms.activeOn i) :
    restrictLoan day (replaceActive a l) = restrictLoan day l := by
  have eq : sampled day (replaceActive a l) = sampled day l := by
    funext d
    change (decide (d ∈ dates day l) && a d) = _
    by_cases h : d ∈ dates day l
    · simp [sampled,h,agree d h]
    simp [sampled,h]
  rw [restrictLoan,eq]
  rfl

end Obligations.Audit.BookBands
