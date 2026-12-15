import Audit.BookBandsAmount
import Obligations.SuretyLifecycle
namespace Obligations.Audit.BookBands
open Surety.Deadline

open Surety Lifecycle
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
  (l : Loan Id Party) (ys : List (Submission Id Party)) (day : Nat)
  (same : ∀ a, a ∈ l.filings ↔ a ∈ ys)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem slice_same (same : ∀ a, a ∈ l.filings ↔ a ∈ ys) (t : Tranche) :
    l.slice t day = ({l with filings := ys} : Loan Id Party).slice t day := by
  have move (terms : Terms Id Party) (key : Id) (tr : Nat) (part : Component)
      (u : Band) (w : Window) (d : Nat) (cut : Option Moment) :
      protection terms key tr part u w d l.filings cut = protection terms key tr part u w d ys cut :=
    same_submissions terms key tr part w d cut l.filings u ys same
  simp only [Loan.slice,move]
  rfl

theorem claims_same (same : ∀ a, a ∈ l.filings ↔ a ∈ ys)
    (d : DemandFacts) (hearing : Option (Hearing Id Party)) (loss : Option (Id × Impairment)) :
    l.claims day d hearing loss = ({l with filings := ys} : Loan Id Party).claims day d hearing loss := by
  simp only [Loan.claims,slice_same l ys day same]
  rfl

end Obligations.Audit.BookBands
