import Catalog
import Exchanges
import OuterProof
import Nested
/-! Во всех формах тип и координаты выданного значения должны сохраняться
на области, заданной фактами, включая дополнительные интервалы и длинные векторы.
Предложение произвольно, в том числе пустое или с повторами. -/
namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 7500000

def Printed (k : Guard) (w : Nat) (cols : Row) (v : Facts) : Prop :=
  (∀ s, accepts (k v) s = true → ∀ r ∈ s, r.length = w) ∧
  (∀ s d, answer (k v) s = some (.value d) →
    d.values.length = cols.length ∧ ∀ r ∈ s, d.values.map some = cols.map (fun i => r.get? i))

def Page (k : Guard) (d : Area) (w : Nat) (cols : Row) : Prop :=
  DocumentLaw k ∧ LivesOn k d ∧ (∃ v, d v) ∧
    (cols.length = 1 ∨ cols.length = 2) ∧ (∀ i ∈ cols, i < w) ∧
    ∀ v, Printed k w cols v

def Full (w : Nat) (cols : Row) (g : Gate) : Prop :=
  ∀ m q b, g = .ready m q b → ∀ r, Licensed m r →
    r.length = w ∧ readable cols q r = true

theorem derive (w : Nat) (cols : Row) (k : Guard) (v : Facts)
    (h : Full w cols (k v)) : Printed k w cols v := by
  constructor
  · intro s ok r hr
    cases g : k v with
    | stop _ _ => simp [g,accepts] at ok
    | ready m q b =>
      have eq := (((document k v).2 m q b g).1 s).mp ok
      exact (h m q b g r ((eq r).mp hr)).1
  · intro s d a
    cases g : k v with
    | stop _ _ => simp [g,answer] at a
    | ready m q b =>
      obtain ⟨exactS,answerS⟩ := (((document k v).2 m q b g).2.1 s d).mp a
      have each : ∀ r ∈ s, d.values.map some = cols.map (fun i => r.get? i) := by
        intro r hr
        have legal := (exactS r).mp hr
        have seen := (h m q b g r legal).2
        simpa only [readable,answerS _ legal,decide_eq_true_eq] using seen
      obtain ⟨r,hr⟩ := available m
      have l := congrArg List.length (each r ((exactS _).mpr hr))
      exact ⟨by simpa using l,each⟩

theorem on_grid {k : Guard} {a : Sheet} {b : Boundary} {w : Nat} {cols : Row}
    (h : Certified k a b w cols) (d : LivesOn k (regular a b)) (v : Facts) :
    Full w cols (k v) := by
  intro m q x e
  have hv : admissible (k v) = true := by rw [e]; rfl
  have within := (d v).mpr ((existing ..).mp hv)
  exact (h.2.2 v within.1).2.2.1 m q x e

theorem bound {k : Guard} {a : Sheet} {b : Boundary} {w : Nat} {cols : Row} {d : Area}
    (h : Certified k a b w cols) (scope : LivesOn k d)
    (arity : cols.length = 1 ∨ cols.length = 2) (inside : ∀ i ∈ cols, i < w)
    (all : ∀ v, Full w cols (k v)) : Page k d w cols := by
  obtain ⟨v,_,s,hv⟩ := h.2.1
  exact ⟨h.1,scope,⟨v,(scope v).mpr ((existing ..).mp ((h.1 v).1.mpr ⟨s,hv⟩))⟩,
    arity,inside,fun f => derive w cols k f (all f)⟩

theorem rejects {k : Guard} {w i j : Nat} {d : Area}
    (pg : Page k d w [i,j]) (v : Facts) (s t : Sheet) (x y : Nat)
    (u : answer (k v) s = some (.value (.pair x y)))
    (bad : ∃ r ∈ t, r.get? i ≠ some x ∨ r.get? j ≠ some y) :
    accepts (k v) t = false := by
  apply Exchange.either_part (k v) s t [i,j] x y _ u
  · obtain ⟨r,h,e⟩ := bad
    refine ⟨r,h,?_⟩
    intro both
    exact e.elim (fun z => z (List.cons.inj both).1)
      (fun z => z (List.cons.inj (List.cons.inj both).2).1)
  · intro t' r a hr
    exact ((((pg.2.2.2.2.2 v).2 t' (.pair x y) a).2 r hr)).symm

def Sized (w : Nat) (m : Menu) := ∀ p ∈ m.all, p.length = w
def Reads (cols : Row) (q : Ask) := ∀ r, readable cols q r = true

theorem line {w : Nat} {p : Pattern} (h : p.length = w) : Sized w (rule p) := by
  simpa [Sized,rule,Menu.all]

theorem combine {w : Nat} {a b : Menu} (x : Sized w a) (y : Sized w b) :
    Sized w (join a b) := by
  intro p h
  have hy : p ∈ a.all ++ b.all := h
  exact ((in_sum ..).mp hy).elim (x p) (y p)

theorem alternative {w : Nat} {e : Nat} {f : Bool → Menu}
    (h : ∀ c, Sized w (f c)) : Sized w (refineFact e f) := by
  unfold refineFact
  split
  · exact combine (h _) (h _)
  · exact h _

theorem one (i : Nat) : Reads [i] (inspectOne i) := by
  intro r
  cases h : r.get? i <;> simp [readable,inspectOne,h,readOne,Data.values]

theorem two (i j : Nat) : Reads [i,j] (inspectTwo i j) := by
  intro r
  cases h : r.get? i <;> cases z : r.get? j <;> simp [readable,inspectTwo,h,z,Data.values]

theorem filter {fs : List Filter} {cols : Row} {q : Ask} (h : Reads cols q) :
    Reads cols (restrict fs q) := by
  intro r
  cases e : masked fs r
  · simpa only [readable,restrict,e,Bool.false_eq_true,ite_false] using h r
  · simp [readable,restrict,e]

theorem printed {w : Nat} {cs : Row} {m : Menu} {q : Ask} {x : Bool}
    (size : Sized w m) (read : Reads cs q) : Full w cs (openCase m q x) := by
  intro z q' y same
  cases same
  rintro r ⟨p,hp,ok⟩
  rw [(fits_iff ..).mp ok]
  exact ⟨(width p []).trans (size p hp),read _⟩

theorem halted (w : Nat) (cs : Row) (e : Stop) : Full w cs (halt e) := by
  intro m q x h; cases h

theorem base {w : Nat} {cs : Row} (a : Sheet) (j : Time → Row → Gate)
    (h : ∀ t xs, Full w cs (j t xs)) (v : Facts) : Full w cs (profile a j v) := by
  unfold profile
  split
  · apply halted
  · split
    · apply h
    · apply halted

theorem interval {w : Nat} {cs : Row} (a : Sheet) (i : Nat) (ok : Nat → Bool)
    (j : Time → Row → Gate) (h : ∀ t xs, Full w cs (j t xs)) (v : Facts) :
    Full w cs (wider a i ok j v) := by
  unfold wider
  split
  · split
    · apply h
    · apply base a j h
  · apply halted
/-- Устройство вопроса для конкретного кода с доказанным соответствием.
Номер выбирает предмет проверки, не строку результата. -/
structure Card (n : Nat) where
  area : Area
  width : Nat
  indices : Row
  proof : Page (select n) area width indices

def codes : Nat → List Nat
  | 0 => []
  | k+1 => (k+1) :: codes k

theorem member (n k : Nat) (a : 1 ≤ n) (b : n ≤ k) : n ∈ codes k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : n = k+1
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons.mpr (.inr (ih (by omega)))

theorem reliable {n : Nat} (c : Card n) (v : Facts) :
    (c.area v ↔ ∃ s, s ≠ [] ∧ accepts (select n v) s = true) ∧
    Printed (select n) c.width c.indices v ∧
    (∀ s t, accepts (select n v) s = true → accepts (select n v) t = true →
      (∀ r, r ∈ s ↔ r ∈ t) ∧ answer (select n v) s = answer (select n v) t) := by
  refine ⟨c.proof.2.1 v,c.proof.2.2.2.2.2 v,?_⟩
  cases g : select n v with
  | stop _ _ => simp [accepts]
  | ready m q b =>
    have h := ((c.proof.1 v).2 m q b g).2.2
    rw [g] at h
    exact h

end Ledger.Layout
