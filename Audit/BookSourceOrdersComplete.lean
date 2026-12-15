import Audit.BookSourceOrdersCheck
namespace Obligations.Audit.BookSourceOrders
open BookPriority Consistency
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

open BookDiagnosis.Positive BookFill BookFill.ChargeTests BookChronology
open PersonalLiquidationConsistency (Sequence)

def priority : Facts
  | .named => .unknown
  | .obligations => .applicable
  | _ => .absent

def quote (special general : Nat) (usage : Option Nat) : Question :=
  ⟨.namedContract,priority,none,(fun i => if i = .named then special else general),none,usage,none⟩

def single (q : Question) : Requests (Lawsuits String String) := [([suit],q)]

def unresolved := quote 400 500 (some 450)
def stableQuote := quote 450 450 (some 450)
def noUsage := quote 400 500 none
def clash := {stableQuote with contract := some 500}
def extra : Surety.Filing String String := {suit with atTime := ⟨9,0⟩}
def pair : Requests (Lawsuits String String) :=
  [([suit],stableQuote),([suit,extra],quote 500 500 (some 500))]

variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => sheet (termsOf Variant.registered) part objected intact yes seq (some 16) (some 15)
local notation "One" => oneAnswer (termsOf Variant.registered) part objected intact yes seq (some 16) (some 15)
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

theorem moving105 : adaptive (single unresolved) Sheet ∧ ¬ One (single unresolved) := by
  constructor
  · rw [← each105,checkAllEq]; decide
  rw [← once105,checkOneEq]
  decide

theorem same105 : (∃ i, search priority (route .namedContract) = .unknown i) ∧
    One (single stableQuote) := by
  refine ⟨⟨.named,rfl⟩,?_⟩
  rw [← once105,checkOneEq]
  decide

theorem gap105 :
    (∃ f z, justified noUsage f z ∧ ∀ n,
      Composition.Witness ProperPerformanceConsistency.performance (hearing noUsage z n) .undetermined)
      ∧ ¬ adaptive (single noUsage) Sheet := by
  refine ⟨(gapExact noUsage).mp (by decide),?_⟩
  rw [← each105,checkAllEq]
  decide

theorem clash105 : coveredAll clash = true ∧ ¬ adaptive (single clash) Sheet := by
  refine ⟨by decide,?_⟩
  rw [← each105,checkAllEq]
  decide

theorem shared105 : (∀ u ∈ pair, One [u]) ∧ ¬ adaptive pair Sheet := by
  constructor
  · intro u h
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> rw [← once105,checkOneEq] <;> decide
  rw [← each105,checkAllEq]
  decide

end Obligations.Audit.BookSourceOrders
