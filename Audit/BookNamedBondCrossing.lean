import Audit.BookNamedBondCounter
namespace Obligations.Audit.BookNamedBond
open BookPrioritySheet BookChoiceGroups BookRemedies BookFill
open PersonalLiquidationConsistency (Sequence)
open PartialPerformanceConsistency
open BookFill.ChargeTests BookSuretyPayment ParagraphSources Paragraphs
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
variable (f : File) (g : Option Pick) (a : Account) (m : Menu)
variable (mail : BookChoiceGroups.Mail) (gs : Grants)
local notation "Hist" => BookChronology.Lawsuits String String
local notation "F" => finish part objected intact yes seq
local notation "Output" => Full (Block.fields bundle String String (FinalValue F))

open Surety
variable (x : Scenario) (xs : List Scenario)

variable (d : DemandFacts)
def crossing :=
  (∃ y z p, satisfies gs p ∧ ∃ sheets : Hist → Output,
    BookPrioritySheet.writes x.1.1 ⟨m,p,mail⟩ part objected intact yes seq delta sheets ∧
    ∀ w ∈ x :: xs, ∀ ys, Reorder mail ys →
      supports w.1.1 ⟨m,p,ys⟩ part objected intact yes seq delta w.1.2 f g a y z sheets ∧
      ∀ h, masked w.1.1 ⟨m,p,ys⟩ part objected intact yes seq delta d h (sheets h) ∧
        consistent w.1.1 ⟨m,p,ys⟩ part objected intact yes seq delta w.2 h (sheets h)) ∧
  ∃ r, ∀ w ∈ x :: xs, justified w.1 r


theorem crossing105 :
    crossing part objected intact yes seq delta f g a m mail gs x xs d ↔
      passes delta f g a m mail gs x xs = true ∧ window d := by
  rw [decision105 part objected intact yes seq]
  constructor
  · rintro ⟨⟨y,z,p,sat,s,ok,all⟩,why⟩
    have first := all x (by simp) mail (.keep _)
    have yes := (maskedExact _ _ _ _ _ _ _ _ _ [] _ (first.1.2 []).1).mp (first.2 []).1
    refine ⟨⟨⟨y,z,p,sat,s,ok,?_⟩,why⟩,yes⟩
    intro w mem ys r
    have row := all w mem ys r
    exact ⟨row.1,fun h => (row.2 h).2⟩
  rintro ⟨⟨⟨y,z,p,sat,s,ok,all⟩,why⟩,yes⟩
  refine ⟨⟨y,z,p,sat,s,ok,?_⟩,why⟩
  intro w mem ys r
  obtain ⟨old,next⟩ := all w mem ys r
  exact ⟨old,fun h => ⟨(maskedExact _ _ _ _ _ _ _ _ _ h _ (old.2 h).1).mpr yes,next h⟩⟩

theorem pair105 :
    common part objected intact yes seq delta f g a m mail gs x xs ↔
    common part objected intact yes seq delta f g a m mail gs x [] ∧
    ∀ w ∈ xs, common part objected intact yes seq delta f g a m mail gs x [w] := by
  simp only [← decision105,passes,BookPrioritySheet.audit,BookPrioritySheet.passes,
    unanimous,sameReasons,List.map_cons,List.map_nil,List.all_eq_true,Bool.and_eq_true]
  simp
  constructor
  · rintro ⟨⟨⟨old,agree⟩,why⟩,a,b⟩
    exact ⟨⟨old,a⟩,fun w h => ⟨⟨⟨old,agree w h⟩,why w h⟩,a,b w h⟩⟩
  rintro ⟨⟨old,a⟩,all⟩
  exact ⟨⟨⟨old,fun w h => (all w h).1.1.2⟩,fun w h => (all w h).1.2⟩,a,
    fun w h => (all w h).2.2⟩

end Obligations.Audit.BookNamedBond
