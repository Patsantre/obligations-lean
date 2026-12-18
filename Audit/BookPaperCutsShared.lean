import Audit.BookPaperCutsPapers
import Audit.BookPaperCutsShare
namespace Obligations.Audit.BookPaperCuts
open ClaimTransfer ClaimTransfer.Defences
open BookAssetCuts BookCessionPapers
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (b : Bool) (n d : Nat) (xs : Sheets) (k : Nat) (ys ns : List Nat)

def shared :=
  BookAssetCuts.shared part objected intact yes seq true 10 5 45 0 ∧
  (ratio n d).divide 1 true false = .ok ⟨firstStep.quantity,false⟩ ∧
  (paidChain b).stageFor 91 last = .ok (some firstStep) ∧
  (paidChain b).adviceAt last = .ok finalAdvice ∧
  ((paidChain b).atTime last).map (fun s => s.account.remaining) = .ok 0 ∧
  ((inventory xs).outstanding (paidChain b) last).map List.length = .ok k ∧
  judged b ys ns

def accepts :=
  decide (0 < d ∧ n = d ∧ (pending xs).length = k) && accepted b ys ns

local notation "At" => BookPaperCuts.shared part objected intact yes seq

theorem decision105 :
    accepts b n d xs k ys ns = true ↔ At b n d xs k ys ns := by
  have base := (BookAssetCuts.examples105 part objected intact yes seq).1
  have zero : ((paidChain b).atTime last).map (fun s => s.account.remaining) = .ok 0 :=
    (stages b).2.2.2
  have qty : firstStep.quantity = 1 := rfl
  rw [shared,and_iff_right base,qty,one,and_iff_right (continued b).2.1,
    and_iff_right (continued b).1,and_iff_right zero,(continued b).2.2 xs]
  simp [accepts,Except.map,exactDates,and_assoc]

def joint :=
  ∃ f, At f n d xs k ys ns

theorem joint105 :
    (accepts true n d xs k ys ns || accepts false n d xs k ys ns) = true ↔
      joint part objected intact yes seq n d xs k ys ns := by
  rw [Bool.or_eq_true,decision105 part objected intact yes seq,decision105 part objected intact yes seq,joint]
  constructor
  · rintro (a|a)
    · exact ⟨true,a⟩
    · exact ⟨false,a⟩
  · rintro ⟨f,a⟩
    cases f
    · exact Or.inr a
    · exact Or.inl a

theorem limits105 :
    At b n d xs k ys ns ↔ 0 < d ∧ n = d ∧ (pending xs).length = k ∧
      (∀ x ∈ ys, x ≤ (if b then 2 else 4)) ∧ (∀ x ∈ ns, (if b then 2 else 4) < x) := by
  rw [← decision105,accepts,Bool.and_eq_true,decide_eq_true_eq,interval]
  simp [and_assoc]

theorem unique105 (v : Nat) (h : At b n d xs k ys ns)
    (a : (advice b (tick 5)).map Prod.fst = .ok v) :
    ∀ f j, At f n d xs j ys ns → (advice f (tick 5)).map Prod.fst = .ok v →
      f = b ∧ j = k := by
  intro f j h' a'
  have q := ((limits105 ..).mp h).2.2.1
  have u := ((limits105 ..).mp h').2.2.1
  refine ⟨?_,u.symm.trans q⟩
  cases b <;> cases f <;> simp [Except.map,letters.1,letters.2.1] at a a' ⊢ <;> omega

end Obligations.Audit.BookPaperCuts
