import Audit.BookCoupledLinks
namespace Obligations.Audit.BookCoupled
open BookFill
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {I : Type} (link : I → I → Prop) (ok : I → Nat → Prop)

def simultaneous := ∃ n : I → Nat, (∀ i, ok i (n i)) ∧ ∀ i j, link i j → n i = n j

def available (i : I) (n : Nat) := ∀ j, Joined link i j → ok j n

theorem components :
    simultaneous link ok ↔ ∀ i, ∃ n, available link ok i n := by
  constructor
  · rintro ⟨n,a,h⟩ i
    exact ⟨n i,fun j p => by rw [joined_equal link n h p]; exact a j⟩
  intro h
  refine ⟨fun i => (h i).choose,fun i => (h i).choose_spec i (.self i),?_⟩
  intro i j e
  have eq : available link ok i = available link ok j := by
    funext n
    exact propext ⟨fun f k p => f k (.step (.direct e) p),
      fun g k p => g k (.step (.reverse (.direct e)) p)⟩
  have pick (f g : Nat → Prop) (u : ∃ n, f n) (v : ∃ n, g n) (a : f = g) :
      u.choose = v.choose := by subst g; rfl
  exact pick _ _ _ _ eq

def upto : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1)::upto n

theorem range_exact (m n : Nat) : n ∈ upto m ↔ n ≤ m := by
  induction m with
  | zero => simp [upto]
  | succ m ih => simp [upto,ih]; omega

theorem size (m : Nat) : (upto m).length = m+1 := by
  induction m <;> simp_all [upto]

def sample (m : Nat) (i : I) (js : List I) :=
  js.length ≤ m+1 ∧ ∀ j ∈ js, Joined link i j

theorem bounded (m : Nat) :
    simultaneous link (fun i n => n ≤ m ∧ ok i n) ↔
      ∀ i js, sample link m i js → ∃ n ≤ m, ∀ j ∈ js, ok j n := by
  rw [components]
  constructor
  · intro h i js g
    obtain ⟨n,a⟩ := h i
    exact ⟨n,(a i (.self i)).1,fun j b => (a j (g.2 j b)).2⟩
  intro h i
  let members := {j : I // Joined link i j}
  obtain ⟨cs,le,t⟩ := BookBasis.chooseTests (upto m) (fun n (j : members) => ¬ok j.val n)
  obtain ⟨n,a,b⟩ := h i (cs.map Subtype.val) ⟨by rwa [List.length_map,← size],by
    intro j hit
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hit
    exact c.property⟩
  refine ⟨n,fun j p => ⟨a,?_⟩⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨c,u,g⟩ := t n ((range_exact ..).mpr a) ⟨⟨j,p⟩,no⟩
  exact g (b _ (List.mem_map.mpr ⟨c,u,rfl⟩))

end Obligations.Audit.BookCoupled
