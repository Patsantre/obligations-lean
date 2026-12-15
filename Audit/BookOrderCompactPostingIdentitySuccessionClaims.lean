import Audit.BookOrderCompactPostingIdentitySuccessionConsistent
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

def examine : List (Demand P) → Except Issue Bool
  | [] => .ok true
  | x :: xs => do
    let a ← verify reg z r x
    let b ← examine xs
    return a && b

theorem examine_exact (xs : List (Demand P)) :
    examine reg z r xs = .ok true ↔ ∀ x ∈ xs, supports reg z r x := by
  induction xs with
  | nil => simp [examine]
  | cons x xs ih =>
    rw [List.forall_mem_cons,← ih,← verify_exact]
    cases h : verify reg z r x <;> cases k : examine reg z r xs <;>
      simp [examine,h,k,bind,Except.bind,pure,Except.pure]

def addClaims (xs : List (Demand P)) :=
  {z with spans := z.spans ++ xs.map Demand.span}

def examineBook (xs : List (Demand P)) : Except Issue Bool := do
  let result ← (resultOf z).mapError Issue.ledger
  examine reg z result xs

def validBook (xs : List (Demand P)) :=
  ∃ result, resultOf z = .ok result ∧ ∀ x ∈ xs, supports reg z result x

theorem book_exact (xs : List (Demand P)) :
    examineBook reg z xs = .ok true ↔ validBook reg z xs := by
  cases h : resultOf z with
  | error e => simp [examineBook,validBook,h,Except.mapError,bind,Except.bind]
  | ok t => simp [examineBook,validBook,h,Except.mapError,bind,Except.bind,examine_exact]

theorem protectedClaim (xs : List (Demand P)) (h : validBook reg z xs) (m : q ∈ xs)
    (a : State) (ps : List (Pair P)) (k : traced (addClaims z xs) a ps) :
    ∀ i, within q i → ¬a (address q) q.span.cut i := by
  obtain ⟨t,e,u⟩ := h
  obtain ⟨s,w,_,_,l,_⟩ := k
  change resultOf z = .ok s at w
  rw [e] at w
  cases w
  exact unspent _ _ _ _ _ (u _ m)
    (l _ (List.mem_append_of_mem_right _ (List.mem_map_of_mem _ m)))

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
