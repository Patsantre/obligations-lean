import Audit.BookPactRegisterReport
namespace Obligations.Audit.BookPactRegister
open BookNamedBond (Scenario consistent)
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

abbrev Case := Scenario × Version
variable (x : Case) (xs : List Case) (detail : Bool)

def shared :=
  (∃ y z p accounts, satisfies gs p ∧ ∃ sheets : Hist → Output,
    BookPrioritySheet.writes x.1.1.1 ⟨m,p,mail⟩ part objected intact yes seq delta sheets ∧
    ∀ w ∈ x :: xs, ∀ ys, Reorder mail ys →
      supports w.1.1.1 ⟨m,p,ys⟩ part objected intact yes seq delta w.1.1.2 f g a y z sheets ∧
      ∀ h, consistent w.1.1.1 ⟨m,p,ys⟩ part objected intact yes seq delta w.1.2 h (sheets h) ∧
        report detail w.2 (allocated (Block.read bundle (sheets h))) accounts) ∧
  ∃ r, ∀ w ∈ x :: xs, justified w.1.1 r

theorem together105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail ↔
      BookNamedBond.common part objected intact yes seq delta f g a m mail gs x.1 (xs.map Prod.fst) ∧
      ∀ w ∈ x :: xs, feasible w.2 = true ∧ result detail x.2 = result detail w.2 := by
  constructor
  · rintro ⟨⟨y,z,p,ac,sat,s,ok,all⟩,r,why⟩
    refine ⟨⟨⟨y,z,p,sat,s,ok,?_⟩,r,?_⟩,?_⟩
    · intro t mem ys perm
      change t ∈ (x :: xs).map Prod.fst at mem
      obtain ⟨w,u,rfl⟩ := List.mem_map.mp mem
      obtain ⟨h,k⟩ := all w u ys perm
      exact ⟨h,fun i => (k i).1⟩
    · intro t mem
      change t ∈ (x :: xs).map Prod.fst at mem
      obtain ⟨w,u,rfl⟩ := List.mem_map.mp mem
      exact why w u
    have one (w : Case) (u : w ∈ x :: xs) : feasible w.2 = true ∧ ac = result detail w.2 := by
      obtain ⟨base,banks⟩ := all w u mail (.keep _)
      have row := checkedRows _ _ _ _ _ _ _ _ [] _ (base.2 []).1
      exact (reportExact _ _ _ (source _ _ row.2.2.1) _).mp (banks []).2
    intro w u
    exact ⟨(one w u).1,(one x (by simp)).2.symm.trans (one w u).2⟩
  rintro ⟨⟨⟨y,z,p,sat,s,ok,all⟩,r,why⟩,each⟩
  have mem (w : Case) (u : w ∈ x :: xs) : w.1 ∈ x.1 :: xs.map Prod.fst :=
    List.mem_map.mpr ⟨w,u,rfl⟩
  refine ⟨⟨y,z,p,result detail x.2,sat,s,ok,?_⟩,r,fun w u => why w.1 (mem w u)⟩
  intro w u ys perm
  obtain ⟨base,bond⟩ := all w.1 (mem w u) ys perm
  refine ⟨base,?_⟩
  intro i
  have row := checkedRows _ _ _ _ _ _ _ _ i _ (base.2 i).1
  exact ⟨bond i,(reportExact _ _ _ (source _ _ row.2.2.1) _).mpr (each w u)⟩

end Obligations.Audit.BookPactRegister
