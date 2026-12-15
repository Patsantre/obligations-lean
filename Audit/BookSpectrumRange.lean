import Audit.BookSpectrumArchive
namespace Obligations.Audit.BookSpectrum
open Consistency Composition ParagraphFields BookProjection
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open BookCoupled BookFill
variable {I : Type} (link : I → I → Prop) (ok : I → Nat → Prop) (m : Nat)

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | n::ns => subsets ns ++ (subsets ns).map (List.cons n)

theorem count (ns : List Nat) : (subsets ns).length = 2^ns.length := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [subsets,ih,Nat.pow_succ,Nat.mul_two]

theorem included (ns : List Nat) (b : Nat → Bool) : ns.filter b ∈ subsets ns := by
  induction ns with
  | nil => exact List.Mem.head _
  | cons n ns ih =>
    rw [subsets,BookJointChoice.mem_cat,List.filter]
    split
    · exact .inr (List.mem_map.mpr ⟨_,ih,rfl⟩)
    exact .inl ih

def equalAmounts (i j : I) := ∀ n, available link ok i n ↔ available link ok j n

theorem representatives (cap : ∀ i n, ok i n → n ≤ m) :
    ∃ is : List I, is.length ≤ 2^(m+1) ∧ ∀ i, ∃ j ∈ is, equalAmounts link ok i j := by
  letI := Classical.propDecidable
  let signature := fun i => (upto m).filter (fun n => decide (available link ok i n))
  have eq (i : I) (n : Nat) : n ∈ signature i ↔ available link ok i n := by
    simp only [signature,List.mem_filter,range_exact,decide_eq_true_eq]
    exact ⟨And.right,fun a => ⟨cap _ _ (a i (.self i)),a⟩⟩
  obtain ⟨is,le,h⟩ := BookBasis.chooseTests (subsets (upto m)) (fun xs i => signature i = xs)
  rw [count,size] at le
  refine ⟨is,le,?_⟩
  intro i
  obtain ⟨j,b,e⟩ := h (signature i) (included ..) ⟨i,rfl⟩
  exact ⟨j,b,fun n => by rw [← eq i,← eq j,e]⟩

theorem short (i : I) :
    ∃ js : List I, sample link m i js ∧
      ∀ n ≤ m, (∀ j ∈ js, ok j n) ↔ available link ok i n := by
  let members := {j : I // Joined link i j}
  obtain ⟨cs,le,t⟩ := BookBasis.chooseTests (upto m) (fun n (j : members) => ¬ok j.val n)
  have hit : ∀ j ∈ cs.map Subtype.val, Joined link i j := by
    intro j h
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    exact u.property
  refine ⟨cs.map Subtype.val,⟨by rwa [List.length_map,← size],hit⟩,?_⟩
  intro n g
  constructor
  · intro a j p
    apply Classical.byContradiction
    intro bad
    obtain ⟨c,v,b⟩ := t n ((range_exact ..).mpr g) ⟨⟨j,p⟩,bad⟩
    exact b (a _ (List.mem_map.mpr ⟨c,v,rfl⟩))
  exact fun a j b => a j (hit j b)

end Obligations.Audit.BookSpectrum
