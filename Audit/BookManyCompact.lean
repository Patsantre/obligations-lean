import Audit.BookManyModel
namespace Obligations.Audit.BookManyCompact
open BookManyPayments BookManyModel BookAcrossPayments BookAfterCut Consistency
open BookSameData (Facts Expenses)
open PaymentComponents (Debt)
open SuretyConsistency (FilingBounds)
open BookAcrossWitness (noneRequired)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {I : Type} {z : Facts} {d : Debt}
variable (r : Policy) (p : Prior z d) (a : I → Request z d)

inductive Fact (I : Type) where
  | old (x : FilingBounds) (n : Nat)
  | range (i : I)
  | useKey (i : I) (x : FilingBounds)

def given : Fact I → Prop
  | .old x n => priorKeys p x n
  | .range _ => True
  | .useKey i x => sees a i x

def meets (o : Answer I) : Fact I → Prop
  | .old x n => o.2.choose x = n
  | .range i => (a i).low ≤ o.1 i ∧ o.1 i ≤ (a i).high
  | .useKey i x => o.2.choose x = o.1 i

abbrev Atom (p : Prior z d) (a : I → Request z d) := Subtype (given p a)
def respectsList (o : Answer I) (ts : List (Atom p a)) := ∀ t ∈ ts, meets a o t.val

def forces (q : Answer I → Prop) :=
  ∃ ts : List (Atom p a), ∀ o : Answer I, total o.2.choose → follows r o.2.choose →
    respectsList p a o ts → q o

theorem one (t : Fact I) (h : given p a t) : forces r p a (fun o => meets a o t) :=
  ⟨[⟨t,h⟩],fun _ _ _ b => b ⟨t,h⟩ (.head _)⟩

theorem combine {q u v : Answer I → Prop} (x : forces r p a q) (y : forces r p a u)
    (f : ∀ o, total o.2.choose → follows r o.2.choose → q o → u o → v o) :
    forces r p a v := by
  obtain ⟨xs,h⟩ := x
  obtain ⟨ys,k⟩ := y
  exact ⟨xs ++ ys,fun o ok ord b => f o ok ord
    (h o ok ord fun t m => b t (List.mem_append_of_mem_left _ m))
    (k o ok ord fun t m => b t (List.mem_append_of_mem_right _ m))⟩

theorem valid {v : Review z d} {x} (h : current v x) : usable x := by
  obtain ⟨w,_,g⟩ := h
  exact validKey w _ g

theorem oldValid {x n} (h : priorKeys p x n) : usable x := by
  obtain ⟨w,_,g⟩ := h
  exact validKey w _ g

theorem lowerFinite {i : I} {n} (h : lower r p a i n) :
    forces r p a (fun o => n ≤ o.1 i) := by
  rcases h with rfl|⟨x,b,rfl⟩|⟨x,y,c,b,k⟩
  · obtain ⟨ts,u⟩ := one r p a (.range i) trivial
    exact ⟨ts,fun o ok ord hit => (u o ok ord hit).1⟩
  · obtain ⟨ts,u⟩ := one r p a (.useKey i x) b
    refine ⟨ts,?_⟩
    intro o ok ord hit
    have eq : o.2.choose x = o.1 i := u o ok ord hit
    exact Nat.le_trans (ok x (valid b)).1 (Nat.le_of_eq eq)
  apply combine r p a (one r p a (.old x n) c) (one r p a (.useKey i y) b)
  intro o _ ord l u
  exact Nat.le_trans (Nat.le_of_eq (Eq.symm l))
    (Nat.le_trans (ord x y (oldValid p c) (valid b) k) (Nat.le_of_eq u))

theorem upperFinite {i : I} {n} (h : upper r p a i n) :
    forces r p a (fun o => o.1 i ≤ n) := by
  rcases h with rfl|⟨x,b,rfl⟩|⟨x,y,b,c,k⟩
  · obtain ⟨ts,u⟩ := one r p a (.range i) trivial
    exact ⟨ts,fun o ok ord hit => (u o ok ord hit).2⟩
  · obtain ⟨ts,u⟩ := one r p a (.useKey i x) b
    refine ⟨ts,?_⟩
    intro o ok ord hit
    have eq : o.2.choose x = o.1 i := u o ok ord hit
    exact Nat.le_trans (Nat.le_of_eq eq.symm) (ok x (valid b)).2
  apply combine r p a (one r p a (.useKey i x) b) (one r p a (.old y n) c)
  intro o _ ord l u
  exact Nat.le_trans (Nat.le_of_eq (Eq.symm l))
    (Nat.le_trans (ord x y (valid b) (oldValid p c) k) (Nat.le_of_eq u))

theorem finitePath {i j : I} (t : Path r a i j) :
    forces r p a (fun o => o.1 i ≤ o.1 j) := by
  induction t with
  | here => exact ⟨[],fun _ _ _ _ => Nat.le_refl _⟩
  | @step j k _ e ih =>
    obtain ⟨x,y,b,c,h⟩ := e
    have step : forces r p a (fun o => o.1 j ≤ o.1 k) := by
      apply combine r p a (one r p a (.useKey j x) b) (one r p a (.useKey k y) c)
      intro o _ ord l u
      exact Nat.le_trans (Nat.le_of_eq (Eq.symm l))
        (Nat.le_trans (ord x y (valid b) (valid c) h) (Nat.le_of_eq u))
    exact combine r p a ih step fun _ _ _ l u => Nat.le_trans l u

variable (e : Expenses) (rows : List BookShareHistory.Row) (points : List BookBeneficiary.Point)
def locally :=
  ∀ ts : List (Atom p a), ∃ o : Answer I,
    outcome z e rows points r noneRequired o.2 ∧ respectsList p a o ts

theorem holds (all : locally r p a e rows points) {q : Answer I → Prop} (f : forces r p a q) :
    ∃ o, q o := by
  obtain ⟨ts,k⟩ := f
  obtain ⟨o,h,b⟩ := all ts
  exact ⟨o,k o h.1 h.2.1 b⟩

theorem criteria (all : locally r p a e rows points) :
    coherent r (priorKeys p) ∧ safe r p a := by
  constructor
  · constructor
    · intro x n b
      obtain ⟨o,h,k⟩ := all [⟨.old x n,b⟩]
      have eq : o.2.choose x = n := k _ (.head _)
      rw [←eq]
      exact h.1 x (oldValid p b)
    intro x n y m b c k
    obtain ⟨o,h,t⟩ := all [⟨.old x n,b⟩,⟨.old y m,c⟩]
    have u : o.2.choose x = n := t _ (.head _)
    have v : o.2.choose y = m := t _ (.tail _ (.head _))
    rw [←u,←v]
    exact h.2.1 x y (oldValid p b) (oldValid p c) k
  intro i j t l u b c
  have both : forces r p a (fun o => l ≤ o.1 j) :=
    combine _ _ _ (lowerFinite _ _ _ b) (finitePath _ _ _ t) (fun _ _ _ x y => Nat.le_trans x y)
  have ok : forces r p a (fun _ => l ≤ u) :=
    combine _ _ _ both (upperFinite _ _ _ c) (fun _ _ _ x y => Nat.le_trans x y)
  exact (holds _ _ _ _ _ _ all ok).choose_spec

theorem compact105 (start : BookSameData.View z) (link : BookNetReceipts.linked d z)
    (bg : background e rows points) :
    (∃ f, solves r p a e rows points f) ↔ locally r p a e rows points := by
  constructor
  · rintro ⟨f,_,limits,_,_,o,t,h,all,w⟩ ts
    refine ⟨(f,o),⟨t,h,fun _ _ no => False.elim no,w⟩,?_⟩
    rintro ⟨atom,b⟩ _
    cases atom with
    | old x n => exact all x n (.inl b)
    | range i => exact limits i
    | useKey i x => exact all x _ (.inr ⟨i,b,rfl⟩)
  intro test
  obtain ⟨c,s⟩ := criteria _ _ _ _ _ _ test
  exact (many105 _ _ _ _ _ _ start).mpr ⟨⟨link,bg,c⟩,s⟩

theorem finiteConflict105 (start : BookSameData.View z) (link : BookNetReceipts.linked d z)
    (bg : background e rows points) :
    (¬ ∃ f, solves r p a e rows points f) ↔
    ∃ ts : List (Atom p a), ∀ o : Answer I, outcome z e rows points r noneRequired o.2 →
      ¬ respectsList p a o ts := by
  rw [compact105 _ _ _ _ _ _ start link bg]
  constructor
  · intro no
    apply Classical.byContradiction
    intro bad
    exact no fun ts => Classical.byContradiction fun k =>
      bad ⟨ts,fun o h w => k ⟨o,h,w⟩⟩
  rintro ⟨ts,no⟩ all
  obtain ⟨o,b,h⟩ := all ts
  exact no o b h

end Obligations.Audit.BookManyCompact
