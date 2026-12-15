import Audit.BookAfterCutOrder
import Audit.BookJointChoiceSolver
namespace Obligations.Audit.BookEditions
open BookAfterCut BookAfterCutOrder
open BookJointChoice (bind_mem)
open BookSameData (Facts Choice Expenses)
open BookAuthorArchive (Journal)
open Surety (Filing)
open SuretyConsistency (FilingBounds)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Document where
  initial : Filing String String
  amendments : List (Nat × Nat)

def versions (d : Nat) (x : Document) :=
  (0,x.initial.principalClaimed) ::
    ((x.amendments.filter (fun a => decide (a.1 ≤ d))).map fun a => (a.1+1,a.2))

def highest : List (Nat × Nat) → Nat
  | [] => 0
  | x::xs => max x.1 (highest xs)

theorem bound (xs : List (Nat × Nat)) (x : Nat × Nat) (h : x ∈ xs) :
    x.1 ≤ highest xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rw [highest]
    rcases List.mem_cons.mp h with rfl|m
    · exact Nat.le_max_left ..
    exact Nat.le_trans (ih m) (Nat.le_max_right ..)

theorem attained (x : Nat × Nat) (xs : List (Nat × Nat)) :
    ∃ y ∈ x::xs, y.1 = highest (x::xs) := by
  induction xs generalizing x with
  | nil => exact ⟨x,List.Mem.head _,by simp [highest]⟩
  | cons a rest ih =>
    obtain ⟨y,m,e⟩ := ih a
    rw [highest]
    by_cases h : highest (a::rest) ≤ x.1
    · exact ⟨x,List.Mem.head _,(Nat.max_eq_left h).symm⟩
    exact ⟨y,List.Mem.tail _ m,by omega⟩

def menu (d : Nat) (x : Document) :=
  let rows := versions d x
  (rows.filter (fun a => decide (a.1 = highest rows))).map Prod.snd

theorem latest (d : Nat) (x : Document) (n : Nat) :
    n ∈ menu d x ↔ ∃ k, (k,n) ∈ versions d x ∧ ∀ a ∈ versions d x, a.1 ≤ k := by
  constructor
  · intro h
    obtain ⟨⟨k,v⟩,t,rfl⟩ := List.mem_map.mp h
    obtain ⟨mem,eq⟩ := List.mem_filter.mp t
    have e : k = highest (versions d x) := of_decide_eq_true eq
    exact ⟨k,mem,fun a m => e.symm ▸ bound _ a m⟩
  rintro ⟨k,h,b⟩
  obtain ⟨a,m,e⟩ := attained (0,x.initial.principalClaimed)
    ((x.amendments.filter (fun a => decide (a.1 ≤ d))).map fun a => (a.1+1,a.2))
  have hit : highest (versions d x) ≤ k := e ▸ b a m
  exact List.mem_map.mpr ⟨(k,n),List.mem_filter.mpr
    ⟨h,decide_eq_true (Nat.le_antisymm (bound _ _ h) hit)⟩,rfl⟩

theorem offered (d : Nat) (x : Document) : ∃ n, n ∈ menu d x := by
  obtain ⟨a,m,e⟩ := attained (0,x.initial.principalClaimed)
    ((x.amendments.filter (fun a => decide (a.1 ≤ d))).map fun a => (a.1+1,a.2))
  exact ⟨a.2,List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨m,decide_eq_true e⟩,rfl⟩⟩

def edge (upper : Bool) : List Nat → Nat
  | [] => 0
  | [x] => x
  | x::y::ys =>
    if upper then max x (edge upper (y::ys)) else min x (edge upper (y::ys))

theorem extrema (xs : List Nat) (someRow : ∃ n, n ∈ xs) :
    edge false xs ∈ xs ∧ edge true xs ∈ xs ∧ ∀ n ∈ xs, edge false xs ≤ n ∧ n ≤ edge true xs := by
  induction xs with
  | nil => obtain ⟨_,h⟩ := someRow; cases h
  | cons x xs ih =>
    cases xs with
    | nil => simp [edge]
    | cons y ys =>
      obtain ⟨l,h,b⟩ := ih ⟨y,List.Mem.head _⟩
      rw [edge,edge]
      simp only [Bool.false_eq_true,if_false,if_true]
      refine ⟨?_,?_,?_⟩
      · by_cases e : x ≤ edge false (y::ys)
        · rw [Nat.min_eq_left e]; exact List.Mem.head _
        rw [Nat.min_eq_right (by omega)]; exact List.Mem.tail _ l
      · by_cases e : edge true (y::ys) ≤ x
        · rw [Nat.max_eq_left e]; exact List.Mem.head _
        rw [Nat.max_eq_right (by omega)]; exact List.Mem.tail _ h
      intro n hn
      rcases List.mem_cons.mp hn with rfl|m
      · omega
      have := b n m
      omega


def useAmount (x : Document) (n : Nat) : Revision := ⟨x.initial,0,n⟩

def alternatives (d : Nat) : List Document → List (List Revision)
  | [] => [[]]
  | x::xs => (menu d x).bind fun n => (alternatives d xs).map (useAmount x n :: ·)

def extreme (d : Nat) (upper : Bool) (xs : List Document) :=
  xs.map fun x => useAmount x (edge upper (menu d x))

theorem member (d : Nat) (upper : Bool) (xs : List Document) :
    extreme d upper xs ∈ alternatives d xs := by
  induction xs with
  | nil => exact List.Mem.head _
  | cons x xs ih =>
    have e := extrema _ (offered d x)
    have h : edge upper (menu d x) ∈ menu d x := by cases upper; exact e.1; exact e.2.1
    exact bind_mem.mpr ⟨_,h,List.mem_map_of_mem _ ih⟩

theorem noDuplicate (d : Nat) (xs : List Document) (vs : List Revision) (h : vs ∈ alternatives d xs) :
    (journal d vs).length = xs.length ∧
    (journal d vs).map (·.atTime) = xs.map (·.initial.atTime) := by
  induction xs generalizing vs with
  | nil =>
    have eq : vs = [] := by simpa [alternatives] using h
    subst vs
    exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨n,_,t⟩ := bind_mem.mp h
    obtain ⟨ys,m,rfl⟩ := List.mem_map.mp t
    have w := ih ys m
    change (version d (useAmount x n)::journal d ys).length = _ ∧
      (version d (useAmount x n)::journal d ys).map _ = _
    have keep : (version d (useAmount x n)).atTime = x.initial.atTime := by simp [version,useAmount]
    simp only [List.length_cons,List.map_cons,w.1,w.2,keep]
    exact ⟨trivial,trivial⟩

open BookChronology (State)
theorem between (z : Facts) (ps : History) (d : Nat) (xs : List Document) (vs : List Revision)
    (h : vs ∈ alternatives d xs) (a b c : State) (l : leState a b) (u : leState b c) :
    leState (run z ps d (extreme d false xs) a) (run z ps d vs b) ∧
    leState (run z ps d vs b) (run z ps d (extreme d true xs) c) := by
  induction xs generalizing vs a b c with
  | nil =>
    have eq : vs = [] := by simpa [alternatives] using h
    subst vs
    exact ⟨l,u⟩
  | cons x xs ih =>
    obtain ⟨n,hn,t⟩ := bind_mem.mp h
    obtain ⟨ys,m,rfl⟩ := List.mem_map.mp t
    obtain ⟨low,high⟩ := (extrema _ (offered d x)).2.2 n hn
    have eq (v : Nat) : version d (useAmount x v) = edit x.initial v := by
      simp [version,useAmount,edit]
    apply ih ys m (update z ps d (version d (useAmount x (edge false (menu d x)))) a)
      (update z ps d (version d (useAmount x n)) b)
      (update z ps d (version d (useAmount x (edge true (menu d x)))) c)
    · rw [eq,eq]
      exact compareStep z ps d d (Nat.le_refl _) x.initial _ _ low b a l
    rw [eq,eq]
    exact compareStep z ps d d (Nat.le_refl _) x.initial _ _ high c b u

variable {z : Facts} {ps : History}
def endpoint (t : Day z ps) (xs : List Document) (upper : Bool) :=
  reading t (extreme t.day upper xs)

theorem sandwich (t : Day z ps) (xs : List Document) (vs : List Revision) (h : vs ∈ alternatives t.day xs) :
    below .ordered (endpoint t xs false) (reading t vs) ∧
    below .ordered (reading t vs) (endpoint t xs true) := by
  have zero : leState ⟨0,0,0⟩ ⟨0,0,0⟩ := ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  obtain ⟨a,b⟩ := between z ps t.day xs vs h _ _ _ zero zero
  rw [←summary t,←summary t] at a b
  exact ⟨⟨Nat.le_refl _,a.2.1,a.2.2,a.1⟩,⟨Nat.le_refl _,b.2.1,b.2.2,b.1⟩⟩

end Obligations.Audit.BookEditions
