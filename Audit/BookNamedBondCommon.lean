import Audit.BookNamedBondSheet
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

abbrev Scenario := Facts × Paper
variable (x : Scenario) (xs : List Scenario)

def common :=
  (∃ y z p, satisfies gs p ∧ ∃ sheets : Hist → Output,
    BookPrioritySheet.writes x.1.1 ⟨m,p,mail⟩ part objected intact yes seq delta sheets ∧
    ∀ w ∈ x :: xs, ∀ ys, Reorder mail ys →
      supports w.1.1 ⟨m,p,ys⟩ part objected intact yes seq delta w.1.2 f g a y z sheets ∧
      ∀ h, consistent w.1.1 ⟨m,p,ys⟩ part objected intact yes seq delta w.2 h (sheets h)) ∧
  ∃ r, ∀ w ∈ x :: xs, justified w.1 r

theorem projected (b : Basis) (l : Limits) :
    family x.1 (xs.map Prod.fst) b l ↔ ∃ w ∈ x :: xs, w.1 = (b,l) := by
  change (b,l) ∈ (x :: xs).map Prod.fst ↔ _
  exact List.mem_map

theorem common105 :
    common part objected intact yes seq delta f g a m mail gs x xs ↔
    explained part objected intact yes seq delta f g a m mail gs x.1 (xs.map Prod.fst) ∧
    ∀ w ∈ x :: xs, usable w.2 = true := by
  constructor
  · rintro ⟨⟨y,z,p,sat,s,ok,all⟩,r,why⟩
    refine ⟨⟨⟨y,z,p,sat,s,ok,?_⟩,r,?_⟩,?_⟩
    · intro b u h ys perm
      obtain ⟨⟨⟨b',u'⟩,paper⟩,mem,e⟩ := (projected ..).mp h
      change (b',u') = (b,u) at e
      cases e
      exact (all _ mem ys perm).1
    · intro t h
      change t ∈ (x :: xs).map Prod.fst at h
      obtain ⟨w,mem,rfl⟩ := List.mem_map.mp h
      exact why w mem
    intro w mem
    obtain ⟨old,new⟩ := all w mem mail (.keep _)
    exact (consistentExact _ _ _ _ _ _ _ _ _ [] _ (old.2 []).1).mp (new [])
  rintro ⟨⟨⟨y,z,p,sat,s,ok,all⟩,r,why⟩,papers⟩
  refine ⟨⟨y,z,p,sat,s,ok,?_⟩,r,?_⟩
  · intro w mem ys perm
    have old := all w.1.1 w.1.2 ((projected ..).mpr ⟨w,mem,rfl⟩) ys perm
    exact ⟨old,fun h => (consistentExact _ _ _ _ _ _ _ _ _ h _ (old.2 h).1).mpr (papers w mem)⟩
  exact fun w mem => why w.1 (List.mem_map.mpr ⟨w,mem,rfl⟩)

def passes := audit delta f g a m mail gs x.1 (xs.map Prod.fst) &&
  (x :: xs).all (fun w => usable w.2)

theorem decision105 : passes delta f g a m mail gs x xs = true ↔
    common part objected intact yes seq delta f g a m mail gs x xs := by
  rw [passes,Bool.and_eq_true,List.all_eq_true,common105,← audit105]

end Obligations.Audit.BookNamedBond
