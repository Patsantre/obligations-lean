import Audit.BookPrioritySheetJoint
namespace Obligations.Audit.BookPrioritySheet
open BookChoiceGroups PartialPerformanceConsistency BookRemedies
open PersonalLiquidationConsistency (Sequence)
set_option maxHeartbeats 3000000

abbrev Facts := Basis × Limits

def signature (x : Facts) : Nat × Bool :=
  (if appliesPart x.1 then if x.1.permitsPart then 2 else 1 else 0, appliesAccord x.2)

theorem signatureExact (part : Bool) (x w : Facts) :
    signature x = signature w ↔
    answer x.1 = answer w.1 ∧ result x.2 .sarbash part = result w.2 .sarbash part := by
  unfold signature answer result
  cases appliesPart x.1 <;> cases appliesPart w.1 <;>
    cases x.1.permitsPart <;> cases w.1.permitsPart <;>
    cases appliesAccord x.2 <;> cases appliesAccord w.2 <;> simp

def family (x : Facts) (xs : List Facts) (b : Basis) (l : Limits) :=
  (b,l) ∈ x :: xs

def unanimous (x : Facts) (xs : List Facts) :=
  xs.all fun w => signature x == signature w

theorem unanimity (part : Bool) (x : Facts) (xs : List Facts) :
    unanimous x xs = true ↔ agree part (answer x.1) (result x.2 .sarbash part) (family x xs) := by
  simp only [unanimous,List.all_eq_true,beq_iff_eq]
  constructor
  · intro all b l h
    apply (signatureExact part x (b,l)).mp
    rcases List.mem_cons.mp h with e|mem
    · rw [e]
    exact all _ mem
  rintro h ⟨b,l⟩ mem
  exact (signatureExact ..).mpr (h b l (List.mem_cons.mpr (.inr mem)))

variable (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
variable (f : File) (g : Option Pick) (a : Account) (m : Menu)
variable (mail : BookChoiceGroups.Mail) (gs : Grants) (x : Facts) (xs : List Facts)
def passes := accepted delta f g a m mail gs && unanimous x xs

theorem decision105 :
    passes delta f g a m mail gs x xs = true ↔
    ∃ y z, joint x.1 part objected intact yes seq delta f g a y z m mail gs (family x xs) := by
  have mem : family x xs x.1 x.2 := by simp [family]
  rw [passes,Bool.and_eq_true,accepted105 part objected intact yes seq,unanimity part]
  constructor
  · exact fun h => ⟨_,_,(joint105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mem).mpr h⟩
  rintro ⟨y,z,h⟩
  obtain ⟨all,common⟩ := (joint105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mem).mp h
  obtain ⟨rfl,rfl⟩ := common _ _ mem
  exact ⟨all,common⟩

theorem conflictExact (part : Bool) (x : Facts) (xs : List Facts) :
    unanimous x xs = false ↔
      ∃ w ∈ xs, answer x.1 ≠ answer w.1 ∨ result x.2 .sarbash part ≠ result w.2 .sarbash part := by
  rw [← Bool.not_eq_true]
  simp only [unanimous,List.all_eq_true,beq_iff_eq]
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro w mem
    exact (signatureExact part x w).mpr
      ⟨Classical.byContradiction fun n => no ⟨w,mem,.inl n⟩,
       Classical.byContradiction fun n => no ⟨w,mem,.inr n⟩⟩
  rintro ⟨w,mem,h⟩ eq
  have ok := (signatureExact part x w).mp (eq w mem)
  exact h.elim (fun n => n ok.1) (fun n => n ok.2)

end Obligations.Audit.BookPrioritySheet
