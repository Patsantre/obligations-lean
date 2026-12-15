import Audit.BookBandsActive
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
def replaceActive := {l with terms := {l.terms with activeOn := a}}

theorem slice_active (h : ∀ f ∈ l.filings, a f.filedOn = l.terms.activeOn f.filedOn)
    (b : Tranche) : (replaceActive a l).slice b day = l.slice b day := by
  let old := {l.terms with effectiveFrom := max l.signed.serial l.terms.effectiveFrom}
  have eq (k : Id) (r : Nat) (p : Component) (v : Band) (win : Window) (d : Nat) (c : Option Moment) :
      protection {old with activeOn := a} k r p v win d l.filings c =
        protection old k r p v win d l.filings c :=
    protected_active _ _ _ _ _ _ _ _ _ _ h
  simp only [old] at eq
  simp only [replaceActive,Loan.slice,eq]
  rfl

theorem claims_active (h : ∀ f ∈ l.filings, a f.filedOn = l.terms.activeOn f.filedOn)
    (e : a day = l.terms.activeOn day)
    (d : DemandFacts) (hearing : Option (Hearing Id Party)) (loss : Option (Id × Impairment)) :
    (replaceActive a l).claims day d hearing loss = l.claims day d hearing loss := by
  have move (b : Party) (ds : List (Debt Id Party)) (j : List (Receipt Id)) :
      ({l.terms with debtor := b,activeOn := a} : Terms Id Party).amount day ds j loss hearing =
        ({l.terms with debtor := b} : Terms Id Party).amount day ds j loss hearing :=
    amount_active {l.terms with debtor := b} day a e _ _ _ _
  simp only [Loan.claims,slice_active day a l h]
  simp only [replaceActive,move]
  rfl

end Obligations.Audit.BookBands
