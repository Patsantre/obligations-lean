import Audit.BookRepriceScan
namespace Obligations.Audit.BookReprice
open BookFill.ChargeTests BookSanctionTests
open PersonalLiquidationConsistency (Sequence)
open BookAfterCut (Policy)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def aligned (e : Edit) (xs : List Notice) := answer e xs = answer e (xs.map qualify)

def opening : List Notice → Nat
  | [] => 0
  | a::xs => max (if a.day = 1 then a.value - 1400 else 0) (opening xs)

theorem splitDays (xs : List Notice) : peak xs = max (opening xs) (peak (xs.map qualify)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [peak,opening,List.map_cons,peak,ih]
    by_cases h : a.day = 1
    · simp [qualify,h,reach,paid] <;> omega
    simp [qualify,h] <;> omega

theorem aligned_iff (e : Edit) (xs : List Notice) :
    aligned e xs ↔ min (limit e) (opening xs) ≤ answer e (xs.map qualify) := by
  unfold aligned answer
  rw [splitDays xs,takeCap]
  omega

theorem later (e : Edit) (xs : List Notice) (late : ∀ a ∈ xs, 2 ≤ a.day) : aligned e xs := by
  have eq : xs.map qualify = xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have h := late a (List.mem_cons_self ..)
      rw [List.map_cons,ih (fun b m => late b (List.mem_cons_of_mem a m))]
      simp [qualify,show a.day ≠ 1 by omega]
  unfold aligned
  rw [eq]

def every : Demand := fun i xs n =>
  ∃ e as_, i = some e ∧ xs = journal as_ ∧ n = answer e as_ ∧ aligned e as_

theorem allCorrect : correct every := by
  rintro _ _ _ ⟨e,as_,rfl,rfl,rfl,_⟩
  exact detailed e as_

variable (part objected intact yes : Bool) (seq : Sequence)
local notation "OK" => BookGround.audit105 policy part objected intact yes seq (some 16) none
theorem original : OK :=
  ((BookGround.cases105 part objected intact yes seq (some 16) none).1.mpr ⟨rfl,True.intro⟩)

theorem all105 (r : Policy) :
    strict policy part objected intact yes seq (some 16) none r every ∧
    staged policy part objected intact yes seq (some 16) none r every := by
  have tot : BookAfterCut.total BookAfterCut.lo := fun _ h => ⟨Nat.le_refl _,h⟩
  have order : BookAfterCut.follows r BookAfterCut.lo := fun a b _ _ h => (BookAfterCut.ends r a b h).1
  have data := (useAll _ _ _ _ _ _ _ _ _ tot).mpr (original part objected intact yes seq)
  have pick (i xs n) (mem : every i xs n) : BookAfterCut.lo (signature i xs) = n := by
    rcases mem with ⟨e,as_,rfl,rfl,rfl,h⟩
    exact (read e as_).trans h.symm
  exact ⟨⟨_,tot,order,data,fun i xs n h => ⟨pick i xs n h,allCorrect i xs n h⟩⟩,
    ⟨_,tot,order,data,fun i xs n h => ⟨Nat.le_of_eq (pick i xs n h).symm,allCorrect i xs n h⟩⟩⟩

def lower : Edit := ⟨1600,false,by decide⟩
def dayOne := [{suit with atTime := ⟨1,0⟩,principalClaimed := 2100}]

theorem reduction :
    answer lower [⟨3,700,by decide⟩] = 200 ∧
    BookAfterCut.lo (signature none [suit]) = 400 ∧
    BookLife.result (facts lower) [suit] = .amount 200 := ⟨rfl,rfl,rfl⟩

theorem firstDay :
    BookAfterCut.hi (signature (some lower) dayOne) = 0 ∧
    BookLife.result (facts lower) dayOne = .amount 200 := ⟨rfl,rfl⟩

theorem fullyRevised (r : Policy) :
    ∃ g, BookAfterCut.total g ∧ BookAfterCut.follows r g ∧
      consistent policy part objected intact yes seq (some 16) none g ∧
      ∀ e xs, BookLife.cap (BookLife.result (facts e) (journal (xs.map qualify))) =
        some (g (signature (some e) (journal xs))) := by
  have tot : BookAfterCut.total BookAfterCut.lo := fun _ h => ⟨Nat.le_refl _,h⟩
  refine ⟨_,tot,fun a b _ _ h => (BookAfterCut.ends r a b h).1,
    (useAll _ _ _ _ _ _ _ _ _ tot).mpr (original part objected intact yes seq),?_⟩
  intro e xs
  rw [read,detailed]

theorem incompatible (r : Policy) :
    ¬ staged policy part objected intact yes seq (some 16) none r
      (fun i xs n => i = some lower ∧ xs = dayOne ∧ n = 200) := by
  rw [staged105]
  intro h
  have no := h.2.2 _ _ _ ⟨rfl,rfl,rfl⟩
  rw [firstDay.1] at no
  contradiction

end Obligations.Audit.BookReprice
