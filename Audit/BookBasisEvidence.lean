import Audit.BookBasisRange
namespace Obligations.Audit.BookBasis
open BookFill BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)

open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
variable (part objected intact yes : Bool) (seq : Sequence)

variable {J : Type} (m : Mode) (test : J → Pair → Bool)
  (journal : J → Lawsuits String String)

def candidates (js : List J) := (space m).filter fun v => js.all fun j => test j v

def explains (js : List J) (v : Pair) :=
  scenario105 (contract m) part objected intact yes seq v.1 v.2 ∧
    ∀ j ∈ js, test j v = true ∧
      localCase (contract m) part objected intact yes seq v.1 v.2 (journal j)

theorem candidates_exact (js : List J) (v : Pair) :
    v ∈ candidates m test js ↔ explains part objected intact yes seq m test journal js v := by
  rw [candidates,List.mem_filter,space_exact part objected intact yes seq,List.all_eq_true]
  exact ⟨fun h => ⟨h.1,fun j b => ⟨h.2 j b,(local_archive ..).mpr h.1⟩⟩,
    fun h => ⟨h.1,fun j b => (h.2 j b).1⟩⟩

def simultaneous :=
  ∃ v : Pair, scenario105 (contract m) part objected intact yes seq v.1 v.2 ∧
    ∀ j, test j v = true ∧ localCase (contract m) part objected intact yes seq v.1 v.2 (journal j)

theorem obstruction :
    ¬ simultaneous part objected intact yes seq m test journal ↔
      ∃ js : List J, js.length ≤ (space m).length ∧ candidates m test js = [] := by
  constructor
  · intro no
    obtain ⟨js,le,hit⟩ := chooseTests (space m) (fun v j => test j v ≠ true)
    refine ⟨js,le,?_⟩
    cases e : candidates m test js with
    | nil => rfl
    | cons v tail =>
      have mem : v ∈ candidates m test js := by rw [e]; exact .head _
      have ok := (candidates_exact part objected intact yes seq m test journal js v).mp mem
      exfalso
      apply no
      refine ⟨v,ok.1,fun j => ⟨?_,(local_archive ..).mpr ok.1⟩⟩
      apply Classical.byContradiction
      intro bad
      obtain ⟨u,b,n⟩ := hit v ((space_exact part objected intact yes seq m v).mpr ok.1) ⟨j,bad⟩
      exact n (ok.2 u b).1
  rintro ⟨js,_,bad⟩ ⟨v,h,g⟩
  have mem := (candidates_exact part objected intact yes seq m test journal js v).mpr
    ⟨h,fun j _ => g j⟩
  rw [bad] at mem
  cases mem

theorem singleList (js : List J) (all : ∀ j, j ∈ js) :
    simultaneous part objected intact yes seq m test journal ↔ candidates m test js ≠ [] := by
  constructor
  · intro ok no
    obtain ⟨v,h,g⟩ := ok
    have mem := (candidates_exact part objected intact yes seq m test journal js v).mpr
      ⟨h,fun j _ => g j⟩
    rw [no] at mem
    cases mem
  intro ne
  cases e : candidates m test js with
  | nil => contradiction
  | cons v _ =>
    obtain ⟨ok,h⟩ := (candidates_exact part objected intact yes seq m test journal js v).mp
      (by rw [e]; exact .head _)
    exact ⟨v,ok,fun j => h j (all j)⟩

end Obligations.Audit.BookBasis
