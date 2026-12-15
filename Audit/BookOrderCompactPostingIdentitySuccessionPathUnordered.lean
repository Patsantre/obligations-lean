import Audit.BookOrderCompactPostingIdentitySuccessionPathJoint
import Audit.BookOrderCompactPostingIdentitySuccessionPathRecovery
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
namespace IdentityCheck
namespace Succession
namespace Path
variable (reg : Register P) (z : Snapshot P) (r : Setoff.Result P) (q : Demand P)

def normalize (d : DebtId) : Option (Material P) :=
  match reg d with
  | some (.sequence f) => some (.sequence (chronological f))
  | m => m

def feasible (f : File P) :=
  z.input.seen.before q.span.cut = false ∧
  f.source ∈ obligations z ∧ f.source.target = q.span.target ∧
  0 < q.span.size ∧ q.span.lo + q.span.size ≤ f.source.face ∧
  live r q = .ok q.span.size ∧
  (∃ a, possible q.span.cut z.input.seen f a ∧ authorized q (byPath f a)) ∧
  ∀ d ∈ visible q.span.cut f, openAt r f.source.target d

theorem normalized_exact (f : File P) (h : reg (address q) = some (.sequence f)) :
    supports (normalize reg) z r q ↔ feasible z r q f := by
  have e : normalize reg (address q) = some (.sequence (chronological f)) := by simp [normalize,h]
  rw [supports_exact _ _ _ _ _ e,complete_exact,feasible,visible_sorted]
  simp only [← run_exact,recover,mem_sort]
  rfl

theorem invariant (f g : File P) (s : f.source = g.source) (ch : f.character = g.character)
    (k : Arrangement f.deeds g.deeds) : feasible z r q f ↔ feasible z r q g := by
  have vis : Arrangement (visible q.span.cut f) (visible q.span.cut g) :=
    filtered_order _ _ _ k
  simp only [feasible,s,sameOrder _ _ f g _ s ch k,byPath,sameMembers _ _ vis]
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable (old new : Snapshot P)


variable (reg : Register P) (prior revised : List (Demand P))



variable [DecidableEq (Source files)]
def resolve := audit files watch eqs js qs es old new (normalize reg) prior revised

theorem resolve105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (f : Source files → String) (xs : List Adjustment) :
    (∃ fs, resolve files watch eqs js qs es old new reg prior revised = .ok (some (xs,fs)) ∧ f ∈ fs) ↔
      together files watch eqs js qs es old new (normalize reg) prior revised f xs :=
  audit105 _ _ _ _ _ _ _ _ _ _ _ cj cq ce f xs

end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
