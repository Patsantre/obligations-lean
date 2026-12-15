import Audit.BookBasisCases
namespace Obligations.Audit.BookBasis
open BookFill BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)

open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
variable (part objected intact yes : Bool) (seq : Sequence)

inductive Mode where | recorded | awaiting | minimum deriving DecidableEq
def contract : Mode → BookSanctions.Terms String String
  | .recorded => policy
  | .awaiting => pending
  | .minimum => tiny

abbrev Pair := Option Nat × Option Int
def awards : Mode → List (Option Nat)
  | .recorded => [some 16]
  | .awaiting => (BookJointAmounts.down 27).map fun i => some (12 + i)
  | .minimum => [none]

def differences : List (Option Int) := none :: (BookJointAmounts.down 30).map (fun i : Nat => some (i : Int))
def space (m : Mode) : List Pair :=
  (awards m).bind fun a => differences.map fun d => (a,d)

theorem size (m : Mode) : (space m).length = if m = .awaiting then 896 else 32 := by
  cases m <;> decide

theorem differences_exact (g : Option Int) : g ∈ differences ↔ admittedDifference g := by
  cases g with
  | none => exact iff_of_true (.head _) trivial
  | some n =>
    simp only [differences,List.mem_cons,List.mem_map,Option.some.injEq,admittedDifference]
    constructor
    · rintro (h|⟨i,b,rfl⟩)
      · contradiction
      have := (BookJointAmounts.down_exact ..).mp b
      omega
    exact fun h => .inr ⟨n.toNat,(BookJointAmounts.down_exact 30 n.toNat).mpr (by have e := Int.toNat_of_nonneg h.1; omega),Int.toNat_of_nonneg h.1⟩

theorem awaiting_exact (x : Option Nat) :
    x ∈ awards .awaiting ↔ ∃ n, x = some n ∧ 12 ≤ n ∧ n ≤ 39 := by
  rw [awards,List.mem_map]
  constructor
  · rintro ⟨i,b,rfl⟩
    have := (BookJointAmounts.down_exact ..).mp b
    exact ⟨_,rfl,by omega,by omega⟩
  rintro ⟨n,rfl,h,g⟩
  exact ⟨n-12,(BookJointAmounts.down_exact 27 (n-12)).mpr (by omega),congrArg some (by omega)⟩

theorem space_exact (m : Mode) (v : Pair) :
    v ∈ space m ↔ scenario105 (contract m) part objected intact yes seq v.1 v.2 := by
  obtain ⟨x,g⟩ := v
  have mem : (x,g) ∈ space m ↔ x ∈ awards m ∧ g ∈ differences := by
    rw [space,BookJointChoice.bind_mem]
    constructor
    · rintro ⟨u,b,h⟩
      obtain ⟨z,c,e⟩ := List.mem_map.mp h
      cases e
      exact ⟨b,c⟩
    exact fun h => ⟨x,h.1,List.mem_map.mpr ⟨g,h.2,rfl⟩⟩
  rw [mem,differences_exact]
  cases m with
  | recorded => simp [contract,registered105,awards]
  | awaiting => rw [contract,pending_range105,awaiting_exact]
  | minimum => simp [contract,minimum_gap105,awards]

end Obligations.Audit.BookBasis
