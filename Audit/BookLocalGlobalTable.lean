import Audit.BookLocalGlobalActual
namespace Obligations.Audit.BookLocalGlobal
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open BookHelly
variable {Q O : Type} (qs : List Q) (os : List O) (accept : Q → O → Bool)

def supports (i : Q) (o : O) := accept i o = true
def checkPairs := qs.all fun i => qs.all fun j => os.any fun o => accept i o && accept j o
def blend (x y z : O) :=
  os.any fun w => qs.all fun i =>
    let a := accept i x
    let b := accept i y
    let c := accept i z
    !((a && b) || (b && c) || (c && a)) || accept i w
def checkOp := os.all fun x => os.all fun y => os.all fun z => blend qs os accept x y z

theorem checked (all : ∀ i, i ∈ qs) (full : ∀ o, o ∈ os) :
    checkPairs qs os accept = true ↔ pairs (supports accept) := by
  simp [checkPairs,pairs,supports,List.all_eq_true,List.any_eq_true,all,full]

theorem blend_iff (all : ∀ i, i ∈ qs) (full : ∀ o, o ∈ os) (x y z : O) :
    blend qs os accept x y z = true ↔
      ∃ w, ∀ i, majority (supports accept) x y z i → supports accept i w := by
  simp only [blend,List.any_eq_true,List.all_eq_true,all,full,true_and,true_implies]
  apply exists_congr
  intro w
  apply forall_congr'
  intro i
  unfold majority supports
  cases accept i x <;> cases accept i y <;> cases accept i z <;> simp

theorem op_iff (all : ∀ i, i ∈ qs) (full : ∀ o, o ∈ os) (inh : Nonempty O) :
    checkOp qs os accept = true ↔ twoSuffice (supports accept) := by
  rw [characterization _ qs all,and_iff_right inh]
  simp only [checkOp,List.all_eq_true,full,true_implies,blend_iff qs os accept all full]
  constructor
  · intro h
    exact ⟨fun x y z => (h x y z).choose,fun i x y z => (h x y z).choose_spec i⟩
  rintro ⟨op,h⟩ x y z
  exact ⟨op x y z,fun i => h i x y z⟩

theorem table_iff (all : ∀ i, i ∈ qs) (full : ∀ o, o ∈ os) (inh : Nonempty O) :
    (checkPairs qs os accept && checkOp qs os accept) = true ↔
      ∃ o, ∀ i, accept i o = true := by
  rw [Bool.and_eq_true,checked _ _ _ all full,op_iff _ _ _ all full inh]
  constructor
  · rintro ⟨ps,ok⟩
    obtain ⟨o,h⟩ := ok (fun _ => True) (fun i _ j _ => ps i j)
    exact ⟨o,fun i => h i trivial⟩
  rintro ⟨o,h⟩
  exact ⟨fun i j => ⟨o,h i,h j⟩,fun _ _ => ⟨o,fun i _ => h i⟩⟩

end Obligations.Audit.BookLocalGlobal
