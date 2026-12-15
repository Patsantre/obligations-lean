import Audit.BookOrderCompactPostingExtended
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

local notation "rs" => returns files identify js
local notation "points" => point files identify
variable (old new : Snapshot P)

def overlapParts (r s : Setoff.Result P) := pairs r ++ pairs s

def cross : Except (Damages.Issue String) (List Adjustment × Bool) := do
  let r ← resultOf old
  let s ← resultOf new
  let ps := overlapParts r s
  automatic files identify watch eqs js qs es (extend old ps) (extend new ps)

def inHistory (z : Snapshot P) (vs : J → List (Voucher P)) (ps : List (Pair P)) :=
  ∃ a, pinned rs watch points vs a ∧ traced z a ps

theorem cross105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (xs : List Adjustment) :
    cross files identify watch eqs js qs es old new = .ok (xs,true) ↔
      ∃ r s, resultOf old = .ok r ∧ resultOf new = .ok s ∧ report r s = xs ∧
        new.input.seen.before old.input.seen = false ∧ sound rs ∧
        ∃ vs : J → List (Voucher P), (∀ j, realizations (files j) (vs j)) ∧
          (∀ i, check (eqs i) (fun j => answer (vs j)) = true) ∧
          inHistory files identify watch js old vs (overlapParts r s) ∧
          inHistory files identify watch js new vs (overlapParts r s) := by
  cases h : resultOf old with
  | error e => simp [cross,h,bind,Except.bind]
  | ok r =>
    cases k : resultOf new with
    | error e => simp [cross,h,k,bind,Except.bind]
    | ok s =>
      let ps := overlapParts r s
      have u : ∀ w, resultOf old = .ok w → ∀ p ∈ pairs w, p ∈ ps := by
        intro w e
        rw [h] at e
        cases e
        exact fun _ m => List.mem_append_of_mem_left _ m
      have v : ∀ w, resultOf new = .ok w → ∀ p ∈ pairs w, p ∈ ps := by
        intro w e
        rw [k] at e
        cases e
        exact fun _ m => List.mem_append_of_mem_right _ m
      have g : generate (extend old ps) (extend new ps) = .ok (report r s) :=
        (generate_exact ..).mpr ⟨r,s,h,k,rfl⟩
      simp only [cross,h,k,bind,Except.bind,Except.ok.injEq,exists_eq_left']
      rw [automatic105 _ _ _ _ _ _ _ _ _ cj cq ce,g]
      simp only [Except.ok.injEq,shared,compatible,inHistory,
        extended_exact old _ _ u,extended_exact new _ _ v]
      constructor
      · exact fun z => ⟨r,s,rfl,rfl,z⟩
      rintro ⟨_,_,rfl,rfl,z⟩
      exact z

end Posting
end History
end Obligations.Audit.FiniteConsistency
