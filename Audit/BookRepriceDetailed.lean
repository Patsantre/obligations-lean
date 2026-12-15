import Audit.BookRepriceOutcome
namespace Obligations.Audit.BookReprice
open BookLife BookFill.ChargeTests Surety Surety.Deadline BookBands
open BookFill.Intake.OriginTrace.Capital
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Notice where
  day : Nat
  value : Nat
  valid : 1 ≤ day ∧ day ≤ 6

def note (a : Notice) := {suit with atTime := ⟨a.day,0⟩,principalClaimed := a.value}
def journal (as_ : List Notice) : History := as_.map note
def paid (a : Notice) := if a.day = 1 then 0 else if a.day = 2 then 100 else if a.day = 6 then 1400 else 1100
def reach (a : Notice) := paid a + a.value - 1400
def peak : List Notice → Nat
  | [] => 0
  | a::xs => max (reach a) (peak xs)

theorem days (a : Notice) :
    a.day = 1 ∨ a.day = 2 ∨ a.day = 3 ∨ a.day = 4 ∨ a.day = 5 ∨ a.day = 6 := by
  have := a.valid
  omega

variable (e : Edit) (as_ : List Notice)
set_option quotPrecheck false
local notation "L" => loaded e (journal as_)
local notation "F" => Linked.terms L
local notation "W" => Linked.period L 8 endDate (part e)
local notation "K" => (L).key
local notation "R" => (L).filings
local notation "U" => Band.mk 1400 (protectedFace e)
local notation "D" => Linked.detailedPart L 8 endDate (part e)

theorem oneNotice (a : Notice) (certain : Bool) (i : Nat) (hi : 1400 ≤ i) :
    supports F K 1 .principal W 8 (some endDate) false certain i (entry (note a)) ↔
      i - 1400 < reach a := by
  have good : admitted F K 1 .principal 8 (entry (note a)) = true ∧
      weight W 8 (some endDate) false (entry (note a)) = .confirmed ∧
      (entry (note a)).portion = Band.mk (paid a) (paid a+a.value) := by
    obtain ⟨d,n,h⟩ := a
    rcases days ⟨d,n,h⟩ with a|a|a|a|a|a <;> change d = _ at a <;>
      subst d <;> exact ⟨rfl,rfl,rfl⟩
  have le : paid a ≤ 1400 := by unfold paid; split <;> first | decide | split <;> first | decide | split <;> decide
  rw [supports,good.1,good.2.1,good.2.2]
  simp only [inside,accepts,true_or,true_and,and_true]
  unfold reach
  omega

theorem present_iff (certain : Bool) (i : Nat) (hi : 1400 ≤ i) :
    present F K 1 .principal W 8 (some endDate) R false certain i ↔ i - 1400 < peak as_ := by
  have peakEq (l : List Notice) : i - 1400 < peak l ↔ ∃ a ∈ l, i - 1400 < reach a := by
    induction l with
    | nil => simp [peak]
    | cons a l ih => simp only [peak,List.mem_cons,or_and_right,exists_or,exists_eq_left,← ih]; omega
  rw [peakEq]
  constructor
  · rintro ⟨u,m,s⟩
    change u ∈ (as_.map note).map entry at m
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    exact ⟨a,ha,(oneNotice e as_ a certain i hi).mp s⟩
  rintro ⟨a,ha,h⟩
  exact ⟨_,List.mem_map_of_mem entry (List.mem_map_of_mem note ha),
    (oneNotice e as_ a certain i hi).mpr h⟩

theorem measure (certain : Bool) :
    BookBands.count (protectedUnit F K 1 .principal W 8 (some endDate) R U certain) (protectedFace e) =
    min (protectedFace e - 1400) (peak as_) := by
  have same : BookBands.count (protectedUnit F K 1 .principal W 8 (some endDate) R U certain)
      (protectedFace e) =
      BookBands.count (fun i => 1400 ≤ i ∧ i < 1400 + peak as_) (protectedFace e) := by
    apply congr_count
    intro i lt
    have time : 8 ≤ (W).last := by
      change 8 ≤ ((part e).windowAt {} firstDate .absent 7).last
      rw [window]; decide
    have active : (some endDate).any (fun m => decide (m.day ≤ 8)) = true := rfl
    simp only [protectedUnit,inside,lt,time,active,ne_eq,not_true_eq_false,true_or,false_or,
      and_true,true_and]
    by_cases h : 1400 ≤ i
    · rw [present_iff e as_ certain i h]; omega
    simp [h]
  rw [same,interval_count]
  omega

def answer := min (limit e) (peak as_)

theorem detailed :
    BookLife.cap (BookLife.result (facts e) (journal as_)) = some (answer e as_) := by
  apply (determined ..).mpr
  have lower : (D).confirmed = min (protectedFace e - 1400) (peak as_) := by
    unfold Linked.detailedPart
    rw [band,confirmed_count]
    exact measure e as_ true
  have upper : BookBands.upper D = min (protectedFace e - 1400) (peak as_) := by
    unfold BookBands.upper Linked.detailedPart
    rw [band,upper_count]
    exact measure e as_ false
  unfold lowerCash possible answer limit
  rw [lower,upper]
  omega

end Obligations.Audit.BookReprice
