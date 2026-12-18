import Audit.BookBalanceCutsKind
import Audit.BookBalanceCutsBound
namespace Obligations.Audit.BookBalanceCuts
open Damages BookLossCuts CourtInterestSettlement
open Surety (Moment)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (i n a b left : Nat)

open Damages.DefaultInterest

def shared (j k l h : Bool) (s : Sequence) (interest paidFine direct other amount : Nat) :=
  BookLossCuts.shared j k l h s 1400 600 .offset 2100 0 0 (unpaid 31) ∧
  reduced 2600 = .ok 2600 ∧
  (∃ start, start ∈ episodeStarts unpaid 30 36 ∧ inEpisode unpaid start 31 ∧
      ∀ t, t ∈ episodeStarts unpaid 30 36 → inEpisode unpaid t 31 → t = start) ∧
  floors interest = .ok interest ∧
  (rest interest paidFine).penalty = 0 ∧
  (∃ o, o ≤ min direct other ∧
    BookSecondary.remainder (rest interest paidFine).total direct other o = amount)

def accept (interest paidFine direct other amount : Nat) :=
  let v := 500 + max interest 150 - paidFine
  decide (100 ≤ interest ∧ v-(direct+other) ≤ amount ∧ amount ≤ v-max direct other)

theorem decision105 :
    BookBalanceCuts.accept i n a b left = true ↔
    BookBalanceCuts.shared part objected intact yes seq i n a b left := by
  have ready := (episode 31 (by decide) (by decide)).mp (by decide)
  have prev : BookLossCuts.shared part objected intact yes seq 1400 600 .offset 2100 0 0 (unpaid 31) := (BookLossCuts.examples105 part objected intact yes seq).2.1
  have cap : reduced 2600 = .ok 2600 := bound 2600
  rw [BookBalanceCuts.shared,and_iff_right prev,and_iff_right cap,and_iff_right ready,
    threshold,and_iff_right (cleared i n).1,balanceRange,BookBalanceCuts.accept,decide_eq_true_eq]

theorem inverse105 (h : BookBalanceCuts.shared part objected intact yes seq i n a b left)
    (pos : 0 < left) :
    ∃ o, o ≤ min a b ∧ BookSecondary.remainder (rest i n).total a b o = left ∧
      ∀ t, t ≤ min a b → BookSecondary.remainder (rest i n).total a b t = left → t = o := by
  obtain ⟨o,small,val⟩ := h.2.2.2.2.2
  refine ⟨o,small,val,?_⟩
  intro t fits read
  have u := overlapValue i n a b left o pos small val
  have v := overlapValue i n a b left t pos fits read
  omega

end Obligations.Audit.BookBalanceCuts
