import Audit.BookReceiveRegisterRow
namespace Obligations.Audit.BookReceiveRegister
open ProperRecipient RecipientPayment RecipientConsistency BookReceipt
open Consistency Composition BookFill.ChargeTests
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem fitsExact (v : Version) :
    fits v = true ↔ v.route.cash = ⟨2,1500⟩ ∧
      v.route.authority.bindsCreditor = false ∧ seen 3 v.route.receipts = 1000 := by
  have other : (tender v).recipient ≠ (BookRevaluation.frame BookWireTests.sales counter.before).seller := by
    change "получатель" ≠ "К"
    decide
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,entry,credit,other,false_or]
  apply and_congr_right
  intro c
  rw [c]
  cases v.route.authority.bindsCreditor <;> simp

theorem gap (v : Version) (d : Nat) :
    (entry v d).common = none ↔
    v.route.authority = .formerPower false .neitherKnewNorShouldHaveKnown ∧
      v.route.cash.day ≤ d ∧ seen d v.route.receipts < v.route.cash.amount := by
  have other : (tender v).recipient ≠ (BookRevaluation.frame BookWireTests.sales counter.before).seller := by
    change "получатель" ≠ "К"
    decide
  exact (gap_iff v.route d (tender v)).trans (and_iff_right other)

theorem noGap (v : Version) (ok : fits v = true) :
    (∀ d, (entry v d).common ≠ none) ↔
    v.route.authority ≠ .formerPower false .neitherKnewNorShouldHaveKnown := by
  obtain ⟨c,_,seen3⟩ := (fitsExact v).mp ok
  constructor
  · intro h a
    apply h 3
    rw [gap,c,seen3]
    exact ⟨a,by decide,by decide⟩
  intro h d g
  exact h ((gap v d).mp g).1

theorem interval (v : Version) {i j k : Nat} (ij : i ≤ j) (jk : j ≤ k)
    (left : (entry v i).common = none) (right : (entry v k).common = none) :
    (entry v j).common = none := by
  obtain ⟨a,h,_⟩ := (gap v i).mp left
  exact (gap v j).mpr ⟨a,Nat.le_trans h ij,Nat.lt_of_le_of_lt
    (seen_bounds _ jk).1 ((gap v k).mp right).2.2⟩

def lastDay : List AmountOnDay → Nat
  | [] => 0
  | x :: xs => max x.day (lastDay xs)

theorem bound (xs : List AmountOnDay) (x : AmountOnDay) (mem : x ∈ xs) :
    x.day ≤ lastDay xs := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    rw [lastDay]
    rcases List.mem_cons.mp mem with rfl|m
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (ih m) (Nat.le_max_right _ _)

theorem eventual (v : Version) (ok : fits v = true) :
    (∃ k, 3 ≤ k ∧ ∀ d, k ≤ d → (entry v d).common = some 1500) ↔
      total v.route.receipts = 1500 := by
  obtain ⟨c,un,_⟩ := (fitsExact v).mp ok
  have atDate (d) (h : 3 ≤ d) :
      (entry v d).common = some 1500 ↔
      total v.route.receipts = 1500 ∧ ∀ x ∈ v.route.receipts, 0 < x.amount → x.day ≤ d := by
    have t := full v d (by rw [c]; exact Nat.le_trans (by decide : 2 ≤ 3) h)
    simpa [completed,c,un] using t
  constructor
  · rintro ⟨k,h,all⟩
    exact ((atDate k h).mp (all k (Nat.le_refl _))).1
  intro all
  refine ⟨max 3 (lastDay v.route.receipts),Nat.le_max_left _ _,?_⟩
  intro d le
  exact (atDate d (Nat.le_trans (Nat.le_max_left _ _) le)).mpr
    ⟨all,fun x m _ => Nat.le_trans (bound _ x m) (Nat.le_trans (Nat.le_max_right _ _) le)⟩

end Obligations.Audit.BookReceiveRegister
