import Audit.BatchCounterLink

namespace Obligations.Audit.BatchCounterBook
open Consistency Composition BatchPayments BatchSettlement BatchIdentityFields
open BatchSetoffTrace BatchCounterBands BatchCounterOrder BatchCounterSeries
open BatchSetoffSeries (File Case face paymentsTo)
open BatchSetoffDates (applied)
variable {I P Q R : Type} [DecidableEq P]
variable (f : File P Q R) (dir : Directory P) (a : Case P) (hs : List (Instruction P))
  (rs : List Answer) (x : Base I P) (vs : List (Posting P))

def safe :=
  sum Block.amount (actual vs) ≤ face f ∧
  (∀ u, Setoff.Match.unitCount (journal (actual vs)) false u ≤ 1) ∧
  (∀ k ∈ vs.map Posting.target,
    (∀ u, CoverageMultiplicity.hits (slices k vs) u ≤ 1) ∧
    charge k vs = CoverageMultiplicity.net (nominal f k) (slices k vs) ∧
    charge k vs ≤ nominal f k) ∧
  ∀ d, min (paymentsTo f (d+1)) (face f - applied d (actual vs)) =
    min (paymentsTo f (d+1)) (face f - sum Block.amount (actual vs))

theorem verified (ok : acceptable f vs) : safe f vs := by
  obtain ⟨order,separated⟩ := ok
  have tags := tagged _ _ _ _ vs order
  obtain ⟨_,cap,once⟩ := BatchSetoffTrace.safe _ _ _ (BatchSetoffSeries.monotone f) 0 0
    (blocks 0 vs) (Nat.zero_le _) (Nat.zero_le _) order
  rw [Nat.zero_add,total] at cap
  refine ⟨cap,?_,fun k mem => BatchCounterBands.balance k vs _ tags (separated k mem),?_⟩
  · intro u
    rw [← sameUnits 0 vs u]
    exact (once false u).1
  · intro d
    have old := BatchSetoffDates.priority _ _ _ 0 0 (blocks 0 vs) (BatchSetoffSeries.monotone f)
      d (Nat.zero_le _) (Nat.zero_le _) order
    simpa only [Nat.zero_add,total,sameDay] using old

variable (src : BatchTiming.Source P) (cut : Surety.Moment) (s : Archive P)
  (req : I → Request P)

def result :=
  Witness (BatchSetoffLink.initial f src cut s req) a (rs,x) ∧
  replay f dir [] 0 hs = some vs ∧
  BatchCounterLink.path f dir a rs x [] 0 hs vs ∧
  acceptable f vs ∧ safe f vs ∧
  ∀ day, a.knownThrough.day ≤ day → BatchSetoffBook.balance f a rs x (actual vs) day

theorem agree (w : Witness (BatchSetoffLink.initial f src cut s req) a (rs,x))
    (nonempty : hs ≠ []) (run : follows f dir a [] 0 hs vs)
    (ok : acceptable f vs) : result f dir a hs rs x vs src cut s req := by
  obtain ⟨linked,origin⟩ := BatchCounterLink.connect f dir a rs x src cut s req w [] 0 hs vs run
  have proof := verified f vs ok
  exact ⟨w,computed f dir a [] 0 hs vs run,linked,ok,proof,
    fun day _ => BatchSetoffBook.atDay f a rs x (actual vs) day src cut s req w
      (origin nonempty) proof.1⟩

theorem realizable (ok : domain f dir a hs)
    (h : (BatchSetoffLink.initial f src cut s req).admissible a) :
    ∃ ys y entries, result f dir a hs ys y entries src cut s req := by
  obtain ⟨_,nonempty,entries,run,verifiedRows⟩ := ok
  obtain ⟨⟨ys,y⟩,w⟩ := BatchMixedPayments.realizable src cut f.reading f.plan s req f.docs a h
  exact ⟨ys,y,entries,agree f dir a hs ys y entries src cut s req w nonempty run verifiedRows⟩

theorem unique (other : List Answer) (y : Base I P) (zs : List (Posting P))
    (one : result f dir a hs rs x vs src cut s req)
    (two : result f dir a hs other y zs src cut s req) :
    (rs,x,vs) = (other,y,zs) := by
  have eq := BatchMixedPayments.determined src cut f.reading f.plan s req f.docs a _ _ one.1 two.1
  obtain ⟨r,o⟩ := Prod.mk.inj eq
  rw [r,o,Option.some.inj (one.2.1.symm.trans two.2.1)]

end Obligations.Audit.BatchCounterBook
