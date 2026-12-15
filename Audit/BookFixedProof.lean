import Audit.BookFixedScan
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

variable (ids : List I) (edge : I → I → Bool)
  (vs : I → Input P)

def check (rows : List (Notice String)) :=
  conflicts ids edge (fun i => readEntry rows (vs i))

theorem absent (h : describes ds f vs) (all : ∀ i, i ∈ ids) (i j : I) :
    (i,j) ∉ check ids edge vs rows ↔
      (edge i j = true → (entries ds f i).key = (entries ds f j).key →
        compatible (entries ds f i) (entries ds f j)) := by
  unfold check
  rw [found,computed ds f vs h i,computed ds f vs h j]
  have ok := agrees_exact (entries ds f i) (entries ds f j)
  simp only [all,true_and,pass,← ok]
  cases edge i j <;> cases agrees (entries ds f i) (entries ds f j) <;> simp

theorem check105 (h : describes ds f vs) (all : ∀ i, i ∈ ids) :
    JointlyRealizable (shared ds f (fun i j => edge i j = true)) ↔ check ids edge vs rows = [] := by
  rw [shared105]
  constructor
  · intro test
    cases z : check ids edge vs rows with
    | nil => rfl
    | cons pair tail =>
      obtain ⟨i,j⟩ := pair
      have no := (absent ds f ids edge vs h all i j).mpr (test i j)
      exact False.elim (no (z.symm ▸ List.Mem.head _))
  intro empty i j
  apply (absent ds f ids edge vs h all i j).mp
  rw [empty]
  simp

theorem missing_input (rows : List (Notice String)) (i : I) (hit : i ∈ ids)
    (self : edge i i = true) (bad : readEntry rows (vs i) = none) :
    (i,i) ∈ check ids edge vs rows := by
  apply (found ..).mpr
  exact ⟨⟨hit,hit⟩,self,by rw [bad]; rfl⟩

end Fixed
end Obligations.Audit.BookFill.Sales.Timed
