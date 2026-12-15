import Audit.BookOrderCompactPostingIdentitySuccessionEquality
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
variable (reg : Register P) (z : Snapshot P) (r : Setoff.Result P) (q : Demand P)

def compareAt : Bool :=
  match reg (address q) with
  | some (.creditor c) =>
    match compute q.span.cut z.input.seen (.creditor c) with
    | .error _ => false
    | .ok v => equalCells r v q.span.cut
  | _ => true

def confirms :=
  ∀ c, reg (address q) = some (.creditor c) →
    ∃ v, derived q.span.cut z.input.seen (.creditor c) v ∧ sameCells r v q.span.cut

theorem compare_exact : compareAt reg z r q = true ↔ confirms reg z r q := by
  simp only [confirms,← compute_exact]
  cases h : reg (address q) with
  | none => simp [compareAt,h]
  | some m =>
    cases m with
    | sequence f => simp [compareAt,h]
    | debtor a f n => simp [compareAt,h]
    | creditor c =>
      cases k : compute q.span.cut z.input.seen (.creditor c) <;> simp [compareAt,h,k,cells_exact]

def synchronizedAt (xs : List (Demand P)) :=
  ∃ result, resultOf z = .ok result ∧ ∀ x ∈ xs, confirms reg z result x

def verifyAll (xs : List (Demand P)) :=
  match resultOf z with
  | .error _ => false
  | .ok result => xs.all (compareAt reg z result)

theorem verifyAll_exact (xs : List (Demand P)) :
    verifyAll reg z xs = true ↔ synchronizedAt reg z xs := by
  cases h : resultOf z <;> simp [verifyAll,h,synchronizedAt,compare_exact]

def corresponds (xs : List (Demand P)) (a : State) :=
  ∀ x ∈ xs, ∀ c, reg (address x) = some (.creditor c) →
    ∃ v, derived x.span.cut z.input.seen (.creditor c) v ∧
      ∀ i, i < v.source.face → (a (code v.source.target) x.span.cut i ↔ v.parties i = none)

theorem synced (xs : List (Demand P)) (ss : List (Span P))
    (ok : aligned reg z xs ss) (w : synchronizedAt reg z xs) (a : State)
    (ps : List (Pair P)) (claims : List (Demand P))
    (tr : traced (addClaims (expandedBook z ss) claims) a ps) : corresponds reg z xs a := by
  obtain ⟨t,h,g⟩ := ok
  obtain ⟨u,e,k⟩ := w
  rw [h] at e
  cases e
  obtain ⟨r,b,_,_,all,_⟩ := tr
  change resultOf z = .ok r at b
  rw [h] at b
  cases b
  intro x m c p
  obtain ⟨v,d,j⟩ := k x m c p
  obtain ⟨s,n,_,l,_,o,eq,_⟩ := member _ _ _ _ _ _ g m
  rw [p] at l
  cases l
  rw [← compute_exact,(compute_exact ..).mpr d] at o
  cases o
  subst s
  exact ⟨_,d,identical _ _ _ _ j (all _
    (List.mem_append_of_mem_left _ (List.mem_append_of_mem_left _ n)))⟩

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
