import Audit.BookFixed
namespace Obligations.Audit.BookFill.Sales.Timed
open Consistency Composition BookReadings BookChronology Identity Events Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P]
open Origin
variable {a : Archive P} {rows : List (Notice String)}
  (ds : I → Issue a rows sarbash) (f : Policy P)
local notation "S" => applyPolicy (submissions ds) f
local notation "C" => fun i => updated (certified ds f i)
local notation "H" => historiesFrom C
local notation "M" => simultaneous105 C (links C) H (ties S)
namespace Fixed

def remaining (x : Entry P) := x.pool.surety - (x.gross - x.pool.originalCreditor)

variable (b : Record String P)
theorem balance :
    (initial b.source.p b.deal b.order b.data).remaining.surety = remaining (entryOf b) := by
  unfold initial portionAt
  rw [split_exact]
  rfl

theorem positive : 0 < remaining (entryOf b) := by
  rw [← balance]
  exact b.valid.positive

theorem equal_amount (x y : Entry P) (pool : x.pool = y.pool)
    (openX : 0 < remaining x) (openY : 0 < remaining y) :
    remaining x = remaining y ↔
      x.gross = y.gross ∨ (x.gross ≤ x.pool.originalCreditor ∧ y.gross ≤ x.pool.originalCreditor) := by
  simp only [remaining,pool] at openX openY ⊢
  omega

theorem same_result (c : Record String P) (terms : (entryOf b).terms = (entryOf c).terms) :
    assignedValue (initial b.source.p b.deal b.order b.data) b.deal =
      assignedValue (initial c.source.p c.deal c.order c.data) c.deal ↔
      remaining (entryOf b) = remaining (entryOf c) := by
  have buyer : b.deal.buyer = c.deal.buyer := congrArg (fun t => t.2.2.2.1) terms
  have qty : b.deal.quantity = c.deal.quantity := congrArg (fun t => t.2.2.2.2.2) terms
  rw [← balance,← balance]
  rw [← value_eq c.deal]
  unfold assignedValue
  rw [buyer,qty]

theorem pair_exact (i j : I) (key : (entries ds f i).key = (entries ds f j).key) :
    ((entries ds f i).terms = (entries ds f j).terms ∧
      fromDocument ds f i = fromDocument ds f j) ↔ compatible (entries ds f i) (entries ds f j) := by
  have doc (k) : fromDocument ds f k =
      some (assignedValue (initial (certified ds f k).source.p (ds k).deal (ds k).order (ds k).data)
        (ds k).deal) := (certified ds f k).signed
  unfold compatible
  rw [doc i,doc j,Option.some.injEq]
  have iff (terms : (entries ds f i).terms = (entries ds f j).terms) :=
    (same_result (certified ds f i) (certified ds f j) terms).trans
      (equal_amount _ _ (shared_pool ds f i j key terms) (positive _) (positive _))
  exact ⟨fun h => ⟨h.1,(iff h.1).mp h.2⟩,fun h => ⟨h.1,(iff h.1).mpr h.2⟩⟩

end Fixed
end Obligations.Audit.BookFill.Sales.Timed
