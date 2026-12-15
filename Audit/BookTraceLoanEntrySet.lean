import Audit.BookTraceLoanEntryOrder
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Capital
open Surety.Deadline Surety.Lifecycle

namespace Normal
def put (a : Entry) : List Entry → List Entry
  | [] => [a]
  | b::xs => if rank a < rank b then a::b::xs else
      if a = b then b::xs else b::put a xs

def strict : List Entry → Prop
  | [] => True
  | b::xs => (∀ a ∈ xs, rank b < rank a) ∧ strict xs

theorem member (a b : Entry) (xs : List Entry) :
    a ∈ put b xs ↔ a = b ∨ a ∈ xs := by
  induction xs with
  | nil => simp [put]
  | cons c xs ih =>
    rw [put]
    split
    · simp [List.mem_cons]
    split
    · next eq => simp [eq,List.mem_cons,← or_assoc]
    simp only [List.mem_cons,ih]
    exact or_left_comm

theorem put_strict (a : Entry) (xs : List Entry) (h : strict xs) : strict (put a xs) := by
  induction xs with
  | nil => simp [put,strict]
  | cons b xs ih =>
    rw [put]
    split
    · next e =>
      refine ⟨?_,h⟩
      intro c m
      rcases List.mem_cons.mp m with rfl|m
      · exact e
      exact Nat.lt_trans e (h.1 c m)
    · next ge =>
      split
      · exact h
      · next ne =>
        refine ⟨?_,ih h.2⟩
        intro c m
        rcases (member ..).mp m with rfl|m
        · exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt ge) (fun e => ne (rank_inj e.symm))
        exact h.1 c m

theorem unique (xs ys : List Entry) (a : strict xs) (b : strict ys)
    (h : ∀ x, x ∈ xs ↔ x ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => have := h y; simp at this
  | cons x xs ih =>
    cases ys with
    | nil => have := h x; simp at this
    | cons y ys =>
      have eq : x = y := by
        rcases List.mem_cons.mp ((h x).mp (by simp)) with e|m
        · exact e
        rcases List.mem_cons.mp ((h y).mpr (by simp)) with e|n
        · exact e.symm
        exact (Nat.lt_asymm (b.1 x m) (a.1 y n)).elim
      subst y
      apply congrArg (List.cons x)
      apply ih ys a.2 b.2
      intro z
      by_cases e : z = x
      · subst z
        exact ⟨fun m => (Nat.lt_irrefl _ (a.1 x m)).elim,fun m => (Nat.lt_irrefl _ (b.1 x m)).elim⟩
      simpa [List.mem_cons,e] using h z

def arrange (xs : List Entry) := xs.foldr put []

theorem spec (xs : List Entry) : strict (arrange xs) ∧ ∀ x, x ∈ arrange xs ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨trivial,fun _ => Iff.rfl⟩
  | cons x xs ih =>
    refine ⟨put_strict x _ ih.1,?_⟩
    intro z
    change z ∈ put x (arrange xs) ↔ _
    rw [member,ih.2,List.mem_cons]

theorem arrange_exact (xs ys : List Entry) :
    arrange xs = arrange ys ↔ ∀ x, x ∈ xs ↔ x ∈ ys := by
  constructor
  · intro eq x
    rw [← (spec xs).2,← (spec ys).2,eq]
  intro h
  exact unique _ _ (spec xs).1 (spec ys).1 (fun x =>
    ((spec xs).2 x).trans ((h x).trans ((spec ys).2 x).symm))

end Normal
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
