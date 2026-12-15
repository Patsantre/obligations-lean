import Audit.BookOrderCompactPostingCombined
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

variable (b : InputBook P) (xs : List (Row P)) (probes : List (Probe P))

def review : Except (Damages.Issue String) Bool := do
  let r ← Setoff.evaluate b.book b.declarations b.seen
  let ss ← survey r probes
  return decide (rowsOf (baseRows b) (pairs r) = xs) &&
    inspectBook files identify watch eqs js qs es (stampsFor (pairs r) ++ ss)

def explains (r : Setoff.Result P) (a : State) :=
  coherent files identify watch eqs js a ∧ recordedBoth (pairs r) a ∧
  ∀ q ∈ probes, reflects r a q

theorem review105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es) :
    review files identify watch eqs js qs es b xs probes = .ok true ↔
      ∃ r, Setoff.evaluate b.book b.declarations b.seen = .ok r ∧ r.book.records = xs ∧
        sound (returns files identify js) ∧ ∃ a, explains files identify watch eqs js probes r a := by
  cases run : Setoff.evaluate b.book b.declarations b.seen with
  | error err => simp [review,run,bind,Except.bind]
  | ok r =>
    have ok := exactPairs b r (Setoff.evaluate_paired _ _ _ _ run)
    simp only [review,run,bind,Except.bind,Except.ok.injEq,exists_eq_left']
    have same (a : State) := survey_exact r a probes
    cases e : survey r probes with
    | error err =>
      simp [e] at same
      simp [explains,same]
    | ok ss =>
      have split (a : State) : confirmed a (stampsFor (pairs r) ++ ss) ↔
          recordedBoth (pairs r) a ∧ (∀ q ∈ probes, reflects r a q) := by
        rw [← stamps_exact,← same a,e]
        simp only [Except.ok.injEq,exists_eq_left']
        constructor
        · intro h
          exact ⟨fun s k => h s (List.mem_append_of_mem_left _ k),
            fun s k => h s (List.mem_append_of_mem_right _ k)⟩
        rintro ⟨u,v⟩ s k
        exact (splitMem _ _ k).elim (u s) (v s)
      simp only [pure,Except.pure,Except.ok.injEq,Bool.and_eq_true,decide_eq_true_eq,ok.1,
        inspect_exact files identify watch eqs js qs es _ cj cq ce,split,explains]

end Posting
end History
end Obligations.Audit.FiniteConsistency
