import Audit.BookCoupledLimit
namespace Obligations.Audit.BookCoupled
open BookFill
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {I : Type} (connect : I → I → Bool) (domain : I → List Nat)

def agree (x y : I × Nat) := !(connect x.1 y.1 || connect y.1 x.1) || decide (x.2 = y.2)

theorem agreement (x y : I × Nat) : agree connect x y = true ↔
    (connect x.1 y.1 = true ∨ connect y.1 x.1 = true) → x.2 = y.2 := by
  unfold agree
  cases connect x.1 y.1 <;> cases connect y.1 x.1 <;> simp

theorem symmetric : BookEliminate.Rules (agree connect) := by
  constructor
  · exact fun x => (agreement ..).mpr (fun _ => rfl)
  exact fun x y a => (agreement ..).mpr (fun h => ((agreement ..).mp a (Or.symm h)).symm)

def scan (ids : List I) :=
  BookEliminate.decideRows (agree connect) (ids.map fun i => (domain i).map (Prod.mk i))

theorem scan_exact (ids : List I) (all : ∀ i, i ∈ ids) :
    scan connect domain ids = true ↔ simultaneous (fun i j => connect i j = true)
      (fun i n => n ∈ domain i) := by
  rw [scan,BookEliminate.correct _ (symmetric _)]
  constructor
  · rintro ⟨P,c,_,h⟩
    have one (i : I) : ∃ n ∈ domain i, P (i,n) := by
      obtain ⟨q,m,g⟩ := c _ (List.mem_map.mpr ⟨i,all i,rfl⟩)
      obtain ⟨n,b,rfl⟩ := List.mem_map.mp m
      exact ⟨n,b,g⟩
    exact ⟨fun i => (one i).choose,fun i => (one i).choose_spec.1,
      fun i j e => (agreement ..).mp (h _ (one i).choose_spec.2 _ (one j).choose_spec.2) (.inl e)⟩
  rintro ⟨n,g,h⟩
  refine ⟨fun q => q.2 = n q.1,?_,?_,?_⟩
  · intro row m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact ⟨(i,n i),List.mem_map.mpr ⟨_,g i,rfl⟩,rfl⟩
  · rintro ⟨i,m⟩ eq
    change m = n i at eq
    subst m
    exact ⟨_,List.mem_map.mpr ⟨i,all i,rfl⟩,List.mem_map.mpr ⟨_,g i,rfl⟩⟩
  intro x f y e
  apply (agreement ..).mpr
  change x.2 = n x.1 at f
  change y.2 = n y.1 at e
  rw [f,e]
  exact fun a => a.elim (h _ _) (fun b => (h _ _ b).symm)

end Obligations.Audit.BookCoupled
