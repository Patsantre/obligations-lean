import Audit.BookBasisAnchor
namespace Obligations.Audit.BookBasis
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {K : Type} {V : K → Type}

def clash (f g : Report K V) (k : K) :=
  ∃ x y, f k = some x ∧ g k = some y ∧ x ≠ y

def detects (pool : List (Report K V)) (ks : List K) :=
  ∀ f ∈ pool, ∀ g ∈ pool, (∃ k, clash f g k) → ∃ k ∈ ks, clash f g k

theorem chooseTests {X Y : Type} (xs : List X) (p : X → Y → Prop) :
    ∃ ys : List Y, ys.length ≤ xs.length ∧
      ∀ x ∈ xs, (∃ y, p x y) → ∃ y ∈ ys, p x y := by
  induction xs with
  | nil => exact ⟨[],Nat.le_refl _,by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,le,h⟩ := ih
    by_cases can : ∃ y, p x y
    · obtain ⟨y,hit⟩ := can
      refine ⟨y::ys,Nat.succ_le_succ le,?_⟩
      intro z m w
      rcases List.mem_cons.mp m with rfl|t
      · exact ⟨y,.head _,hit⟩
      obtain ⟨b,bm,bh⟩ := h z t w
      exact ⟨b,.tail _ bm,bh⟩
    refine ⟨ys,Nat.le.step le,?_⟩
    intro z m w
    rcases List.mem_cons.mp m with rfl|t
    · contradiction
    exact h z t w

theorem finiteKeys (pool : List (Report K V)) :
    ∃ ks, ks.length ≤ pool.length * pool.length ∧ detects pool ks := by
  let pairs := pool.bind fun f => pool.map fun g => (f,g)
  have size (xs : List (Report K V)) :
      (xs.bind fun f => pool.map fun g => (f,g)).length = xs.length * pool.length := by
    induction xs with
    | nil => simp
    | cons f xs ih =>
      change ((pool.map fun g => (f,g)) ++ (xs.bind fun x => pool.map fun g => (x,g))).length = _
      rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  obtain ⟨ks,le,h⟩ := chooseTests pairs (fun z => clash z.1 z.2)
  refine ⟨ks,Nat.le_trans le (Nat.le_of_eq (size pool)),fun f m g n => h (f,g) ?_⟩
  exact BookJointChoice.bind_mem.mpr ⟨f,m,List.mem_map.mpr ⟨g,n,rfl⟩⟩

def coherent (xs : List (Report K V)) := ∀ f ∈ xs, ∀ g ∈ xs, ∀ k, ¬clash f g k

variable [∀ k, DecidableEq (V k)]
def agreesAt (f g : Report K V) (k : K) :=
  match f k,g k with
  | some x,some y => decide (x = y)
  | _,_ => true

theorem compareAt (f g : Report K V) (k : K) :
    agreesAt f g k = true ↔ ¬clash f g k := by
  cases a : f k <;> cases b : g k <;> simp [agreesAt,clash,a,b]

def check (ks : List K) (xs : List (Report K V)) :=
  xs.all fun f => xs.all fun g => ks.all (agreesAt f g)

theorem checked (ks : List K) (xs pool : List (Report K V)) (enough : detects pool ks)
    (sub : ∀ f ∈ xs, f ∈ pool) : check ks xs = true ↔ coherent xs := by
  simp only [check,List.all_eq_true,compareAt]
  constructor
  · intro h f m g n k bad
    obtain ⟨i,b,t⟩ := enough f (sub f m) g (sub g n) ⟨k,bad⟩
    exact h f m g n i b t
  exact fun h f m g n k _ => h f m g n k

end Obligations.Audit.BookBasis
