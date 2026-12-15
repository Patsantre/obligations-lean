import Audit.BookHellyTriple
namespace Obligations.Audit.BookHelly
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
open BookBasis BookFill BookFill.ChargeTests BookChronology
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable {J : Type} (journal : J → Lawsuits String String)

def caps : Condition → Bounds
  | .low => ⟨12,16,0,30⟩
  | .small => ⟨12,39,0,10⟩
  | .total => ⟨12,39,0,30⟩

def threshold (n : Nat) (i : Condition) (x y : Nat) :=
  decide (i = .total → n ≤ x + y)

theorem monotone (n : Nat) : rising (threshold n) := by
  simp only [rising,threshold,decide_eq_true_iff]
  intro i x y u v hx hy e h
  exact Nat.le_trans (e h) (Nat.add_le_add hx hy)

def sample : Condition → Condition → Pair
  | .low,.small | .small,.low => value 16 10
  | .low,_ | _,.low => value 16 11
  | _,_ => value 17 10

local notation "A" => accepts Mode.awaiting (test caps (threshold 27))

theorem each : pairs (A) := by
  intro i j
  refine ⟨sample i j,?_⟩
  cases i <;> cases j <;> simp only [sample,exact_value] <;> decide

theorem noneTogether (v : Pair) : ¬ ∀ i, (A) i v := by
  intro h
  have a := h .low
  have b := h .small
  have c := h .total
  rcases v with ⟨_|x,_|y⟩ <;> simp [accepts,test,caps,inside,threshold] at a b c
  have := Int.toNat_of_nonneg a.2.2.2.1
  omega

theorem sharp105 (files : Condition → Lawsuits String String) :
    (∀ i j, ∃ v, explains part objected intact yes seq .awaiting
      (test caps (threshold 27)) files [i,j] v) ∧
    ¬ simultaneous part objected intact yes seq .awaiting (test caps (threshold 27)) files ∧
    simultaneous part objected intact yes seq .awaiting (test caps (threshold 26)) files := by
  refine ⟨(onPairs ..).mp each,?_,?_⟩
  · rintro ⟨v,sc,t⟩
    exact noneTogether v (fun i => ⟨(space_exact _ _ _ _ _ _ _).mpr sc,(t i).1⟩)
  have h : ∀ i, accepts .awaiting (test caps (threshold 26)) i (value 16 10) := by
    intro i
    rw [exact_value]
    cases i <;> decide
  have sc := (space_exact part objected intact yes seq .awaiting _).mp (h .low).1
  exact ⟨_,sc,fun i => ⟨(h i).2,(local_archive ..).mpr sc⟩⟩

theorem noOperator (op : Pair → Pair → Pair → Pair) : ¬ stable (A) op := by
  intro s
  obtain ⟨v,h⟩ := finite _ op s ⟨(none,none)⟩ each allThree
  exact noneTogether v fun i => h i (by cases i <;> decide)

end Obligations.Audit.BookHelly
