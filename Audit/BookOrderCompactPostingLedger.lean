import Audit.BookOrderCompactPostingBalances
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Posting
open Refunds
variable (files : J → Dossier P B) (identify : Source files → String)
  {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable (b : InputBook P) (xs : List (Row P)) (ss : List (Span P))

def ledger : Except (Damages.Issue String) Bool := do
  let r ← Setoff.evaluate b.book b.declarations b.seen
  let ok ← balances r ss
  let history ← review files identify watch eqs js qs es b xs (probesOf ss)
  return history && ok

theorem ledger105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es) :
    ledger files identify watch eqs js qs es b xs ss = .ok true ↔
      ∃ r, Setoff.evaluate b.book b.declarations b.seen = .ok r ∧ r.book.records = xs ∧
        sound (returns files identify js) ∧ ∃ a, coherent files identify watch eqs js a ∧
          recordedBoth (pairs r) a ∧ ∀ s ∈ ss, accountsFor r a s := by
  cases run : Setoff.evaluate b.book b.declarations b.seen with
  | error err => simp [ledger,run,bind,Except.bind]
  | ok r =>
    have step : ledger files identify watch eqs js qs es b xs ss = .ok true ↔
        review files identify watch eqs js qs es b xs (probesOf ss) = .ok true ∧
          balances r ss = .ok true := by
      cases h : balances r ss <;>
        cases k : review files identify watch eqs js qs es b xs (probesOf ss) <;>
        simp [ledger,run,h,k,bind,Except.bind,pure,Except.pure]
    rw [step,review105 _ _ _ _ _ _ _ _ _ _ cj cq ce,run]
    simp only [Except.ok.injEq,exists_eq_left',explains,← balances_exact]
    constructor
    · rintro ⟨⟨u,v,a,w,x,y⟩,z⟩
      exact ⟨u,v,a,w,x,y,z⟩
    rintro ⟨u,v,a,w,x,y,z⟩
    exact ⟨⟨u,v,a,w,x,y⟩,z⟩

end Posting
end History
end Obligations.Audit.FiniteConsistency
