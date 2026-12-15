import Audit.BookOrderMixedInterAgainstPoolLaw
import Audit.JournalIntervals
import Audit.BookCoverage
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay
namespace Against
namespace Pool
open Subsidiary (Portion)
open CoverageMultiplicity

structure Leg (P : Type) where
  target : Target P
  part : Portion

abbrev Journal (P : Type) := List (Leg P)
variable (k : Target P)
def portions : Journal P → List Portion
  | [] => []
  | x :: xs => if x.target = k then x.part :: portions xs else portions xs

def total : Journal P → Nat
  | [] => 0
  | x :: xs => (if x.target = k then x.part.hi - x.part.lo else 0) + total xs

def safe (face : Nat) (xs : Journal P) :=
  (portions k xs).all (fun p => decide (p.hi ≤ face)) &&
    JournalIntervals.disjoint face (portions k xs)

def within (face : Nat) (xs : Journal P) :=
  (∀ p ∈ portions k xs, p.hi ≤ face) ∧ Once face (portions k xs)

theorem safe_exact (face : Nat) (xs : Journal P) :
    safe k face xs = true ↔ within k face xs := by
  simp only [safe,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    JournalIntervals.disjoint_iff,within]

theorem once (face : Nat) (xs : Journal P) (h : within k face xs) (u : Nat) :
    hits (portions k xs) u ≤ 1 := by
  by_cases lt : u < face
  · exact h.2 u lt
  have none : (portions k xs).filter (·.has u) = [] := by
    cases t : (portions k xs).filter (·.has u) with
    | nil => rfl
    | cons p ps =>
      have m : p ∈ (portions k xs).filter (·.has u) := by rw [t]; exact .head _
      obtain ⟨hit,v⟩ := List.mem_filter.mp m
      have top := h.1 p hit
      simp [Portion.has] at v
      omega
  simp [hits,none]

theorem capacity (face : Nat) (xs : Journal P) (h : within k face xs) :
    total k xs ≤ face := by
  have eq (ys : Journal P) (ok : ∀ p ∈ portions k ys, p.hi ≤ face) :
      total k ys = CoverageMultiplicity.gross face (portions k ys) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      by_cases e : y.target = k
      · simp only [portions,e,if_true,List.forall_mem_cons] at ok
        simp [total,portions,e,CoverageMultiplicity.gross,Nat.min_eq_right ok.1,ih ok.2]
      simp only [portions,e,if_false] at ok
      simp [total,portions,e,ih ok]
  have zero := (JournalIntervals.noRepeats face _).mp ((JournalIntervals.disjoint_iff face _).mpr h.2)
  rw [eq xs h.1,gross_eq,zero,Nat.add_zero]
  exact BookCoverage.covered_le ⟨0,face⟩ _

theorem plus (xs ys : Journal P) : total k (xs ++ ys) = total k xs + total k ys := by
  induction xs with
  | nil => simp [total]
  | cons _ _ ih => simp [total,ih,Nat.add_assoc]
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
