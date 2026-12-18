import Audit.BookDateCutsClock
import Audit.BookDateCutsRegistry
namespace Obligations.Audit.BookDateCuts
open ClaimTransfer ClaimTransfer.Future ClaimTransfer.Formality
open BookAssetCuts BookPaperCuts BookAssentCuts
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (law : Bool) (k fixed known : Nat) (kind : EntryKind) (r : Nat)

theorem timing :
    (resale k).scheduled purchased (evidence 2 6) last = .ok (some (tick 3)) ↔ k = 3 := by
  constructor
  · intro h
    exact ((acquiredFirst k 3 h).2.resolve_left (by decide))
  · rintro rfl
    exact scheduled 3

theorem partialInfo :
    marked fixed known 3 5 ≠ .ok true ∧ marked fixed known 3 6 = .ok true ↔
      fixed ≤ 3 ∧ known = 6 := by
  simp only [ne_eq,visible]
  omega

def marks (f n : Nat) :=
  (marked f n 3 5 ≠ .ok true ∧ marked f n 3 6 = .ok true) ∧
  marked f n 1 7 ≠ .ok true ∧ marked f n 2 7 = .ok true

theorem exactMarks : marks fixed known ↔ fixed = 2 ∧ known = 6 := by
  rw [marks,partialInfo]
  simp only [ne_eq,visible]
  omega

def window (l : Bool) (t : EntryKind) (n : Nat) :=
  third (facts t n) l (tick 8) .neitherKnewNorShouldKnow ≠ .ok .registered ∧
  third (facts t n) l (tick 9) .unresolved = .ok .registered

theorem exactWindow : window law kind r ↔ kind = .registered ∧ r = 9 := by
  have eq : ∀ (v : Except Formality.Problem Effect),
      v.mapError (fun e => (Sum.inr e : BookDateCuts.Problem)) = .ok .registered ↔
      v = .ok .registered := by intro v; cases v <;> simp [Except.mapError]
  have a := (reduce law kind r).2.2.2.2
  unfold window third
  rw [a.1,a.2.1]
  have b : (effect kind r 8 .neitherKnewNorShouldKnow).mapError
        (fun e => (Sum.inr e : BookDateCuts.Problem)) ≠ .ok .registered ∧
      (effect kind r 9 .unresolved).mapError
        (fun e => (Sum.inr e : BookDateCuts.Problem)) = .ok .registered ↔
      kind = .registered ∧ r = 9 := by
    simp only [ne_eq,eq,entry]
    cases kind <;> simp <;> omega
  cases law <;> exact b

def shared (p o i y : Bool) (s : Sequence) (l : Bool) (date f n : Nat) (t : EntryKind) (u : Nat) :=
  BookAssentCuts.shared p o i y s true true (some 1) 60 45 false ∧
  origin.acquired (upstream l) = .ok purchased ∧
  marks f n ∧ (resale date).scheduled purchased (evidence f n) last = .ok (some (tick 3)) ∧
  window l t u ∧
  compose (facts t u) (resale date) origin (upstream l) (evidence f n) last last =
    .ok (resolved l last none) ∧
  holder (facts t u) l (tick 3) (tick 7) = .ok (5,1,[1,1]) ∧
  holder (facts t u) l last last = .ok (5,0,[1,1])

def accept (date f n : Nat) (t : EntryKind) (u : Nat) :=
  decide (date = 3 ∧ f = 2 ∧ n = 6 ∧ t = .registered ∧ u = 9)

theorem decision105 :
    accept k fixed known kind r = true ↔
    BookDateCuts.shared part objected intact yes seq law k fixed known kind r := by
  rw [accept,decide_eq_true_eq,BookDateCuts.shared,exactMarks,exactWindow]
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    have a := (observations law).2.2
    exact ⟨(BookAssentCuts.examples105 part objected intact yes seq).1,(source law).1,
      ⟨rfl,rfl⟩,(timing 3).mpr rfl,⟨rfl,rfl⟩,(reduce law .registered 9).2.1,a.1,a.2.1⟩
  · rintro ⟨_,_,⟨rfl,rfl⟩,h,w,_⟩
    exact ⟨(timing k).mp h,rfl,rfl,w⟩

end Obligations.Audit.BookDateCuts
