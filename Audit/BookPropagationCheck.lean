import Audit.BookPropagationScan
namespace Obligations.Audit.BookPropagation
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H R K : Type} {V : K → Type}
variable [∀ k, DecidableEq (V k)]
variable (ids : List I) (keys : List K)
variable (rows : I → List (Report K V))

theorem scan_exact (is : ∀ i, i ∈ ids) (ks : ∀ k, k ∈ keys) :
    scan ids keys rows = true ↔ live rows := by
  have someRow (xs : List (Report K V)) : (!xs.isEmpty) = true ↔ ∃ x, x ∈ xs := by
    cases xs <;> simp [List.isEmpty]
    exact ⟨_,.inl rfl⟩
  simp only [scan,List.all_eq_true,someRow,prune_exact ids keys rows is ks]
  exact (bounded rows ids is).symm

def mergeTest (op : Merge K V) (x y z : Report K V) :=
  keys.all fun k => match z k with
    | none => true
    | some v => match x k,y k with
      | some u,some w => decide (op k u w = v)
      | _,_ => false

def pairTest (op : Merge K V) :=
  let rest := prune ids keys rows (bound rows ids)
  ids.all fun i => (rest i).all fun x => (rest i).all fun y =>
    (rows i).any (mergeTest keys op x y)

theorem merge_exact (ks : ∀ k, k ∈ keys) (op : Merge K V) (x y z : Report K V) :
    mergeTest keys op x y z = true ↔ refines op x y z := by
  unfold mergeTest refines
  rw [List.all_eq_true]
  have sub (p : K → Prop) : (∀ k ∈ keys, p k) ↔ ∀ k, p k :=
    ⟨fun h k => h k (ks k),fun h k _ => h k⟩
  rw [sub]
  apply forall_congr'
  intro k
  cases z k <;> cases x k <;> cases y k <;> simp

theorem pair_exact (is : ∀ i, i ∈ ids) (ks : ∀ k, k ∈ keys) (pref : Preference K V) :
    pairTest ids keys rows pref.op = true ↔ pairs rows pref := by
  have rest (i : I) (x) : x ∈ prune ids keys rows (bound rows ids) i ↔
      x ∈ rows i ∧ respects (survives rows) x := by
    rw [prune_exact ids keys rows is ks]
    exact ⟨fun h => ⟨h.1,(final_row rows ids is i x h.1).mpr h.2⟩,
      fun h => ⟨h.1,(final_row rows ids is i x h.1).mp h.2⟩⟩
  simp only [pairTest,List.all_eq_true,List.any_eq_true,rest,merge_exact keys ks]
  exact ⟨fun h i x m a y n b => h i (is i) x ⟨m,a⟩ y ⟨n,b⟩,
    fun h i _ x m y n => h i x m.1 m.2 y n.1 n.2⟩

end Obligations.Audit.BookPropagation
