import Audit.BookEditionsEvidence
namespace Obligations.Audit.BookPaths
open BookEditions BookEditionsCase BookAfterCut BookAfterCutOrder
open BookSameData (Facts Expenses)
open SuretyConsistency (FilingBounds)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {I : Type} {z : Facts} {ps : History}

structure Item (z : Facts) (ps : History) where
  t : Day z ps
  docs : List Document
  low : Nat
  high : Nat

variable (a : I → Item z ps) (r : Policy)
def lower (i : I) := max (a i).low (lo (endpoint (a i).t (a i).docs true))
def upper (i : I) := min (a i).high (hi (endpoint (a i).t (a i).docs false))
def sees (i : I) (x : FilingBounds) :=
  ∃ vs ∈ alternatives (a i).t.day (a i).docs, reading (a i).t vs = x

def edge (i j : I) := ∃ x y, sees a i x ∧ sees a j y ∧ below r x y
inductive Path : I → I → Prop
  | here (i) : Path i i
  | step {i j k} : Path i j → edge a r j k → Path i k

def safe := ∀ i j, Path a r i j → lower a i ≤ upper a j
def fits (f : I → Nat) :=
  (∀ i, lower a i ≤ f i ∧ f i ≤ upper a i) ∧ ∀ i j, edge a r i j → f i ≤ f j

theorem along {f : I → Nat} (ok : fits a r f) {i j} (p : Path a r i j) : f i ≤ f j := by
  induction p with
  | here => exact Nat.le_refl _
  | step _ e ih => exact Nat.le_trans ih (ok.2 _ _ e)

theorem least : safe a r ↔ ∃ f, fits a r f ∧ ∀ g, fits a r g → ∀ i, f i ≤ g i := by
  constructor
  · intro h
    let bound := fun j n => ∀ i, Path a r i j → lower a i ≤ n
    have cap (j) : bound j (upper a j) := fun i p => h i j p
    let f := fun j => (BookSharedHistory.minimum _ _ (cap j)).choose
    have spec (j) : bound j (f j) ∧ ∀ n, bound j n → f j ≤ n :=
      (BookSharedHistory.minimum _ _ (cap j)).choose_spec
    refine ⟨f,⟨fun j => ⟨(spec j).1 j (.here j),(spec j).2 _ (cap j)⟩,?_⟩,?_⟩
    · exact fun i j e => (spec i).2 _ fun k p => (spec j).1 k (.step p e)
    exact fun g ok j => (spec j).2 _ fun i p => Nat.le_trans (ok.1 i).1 (along a r ok p)
  rintro ⟨f,ok,_⟩ i j p
  exact Nat.le_trans (ok.1 i).1 (Nat.le_trans (along a r ok p) (ok.1 j).2)

def asksFor (f : I → Nat) : Request z ps :=
  fun t docs n => ∃ i, one (a i).t (a i).docs (f i) t docs n

theorem lookup (f : I → Nat) (x : FilingBounds) (n : Nat) :
    project (inputs alternatives (asksFor a f)) x n ↔ ∃ i, sees a i x ∧ n = f i := by
  constructor
  · rintro ⟨t,ys,⟨ds,⟨i,ht,hd,hn⟩,vs,m,hy⟩,hx⟩
    subst t ds ys
    exact ⟨i,⟨vs,m,hx⟩,hn⟩
  rintro ⟨i,⟨vs,m,rfl⟩,rfl⟩
  exact ⟨_,_,⟨_,⟨i,rfl,rfl,rfl⟩,vs,m,rfl⟩,rfl⟩

variable (e : Expenses) (xs : List BookShareHistory.Row) (zs : List BookBeneficiary.Point)
def solution (f : I → Nat) :=
  (∀ i, (a i).low ≤ f i ∧ f i ≤ (a i).high) ∧ robust e xs zs r (asksFor a f)

theorem exact105 (start : BookSameData.View z) (f : I → Nat) :
    solution a r e xs zs f ↔ background e xs zs ps ∧ fits a r f := by
  rw [solution,joint105 _ _ _ _ start]
  constructor
  · rintro ⟨bounds,bg,ok,ord⟩
    refine ⟨bg,?_,?_⟩
    · intro i
      have both (b : Bool) : BookEffective.legal (endpoint (a i).t (a i).docs b) (f i) :=
        ok _ _ ((lookup a f _ _).mpr ⟨i,⟨_,member _ _ _,rfl⟩,rfl⟩)
      have l : lo (endpoint (a i).t (a i).docs true) ≤ f i := (both true).1
      have u : f i ≤ hi (endpoint (a i).t (a i).docs false) := (both false).2
      have b := bounds i
      unfold lower upper
      omega
    rintro i j ⟨x,y,h,k,b⟩
    exact ord x _ y _ ((lookup a f _ _).mpr ⟨i,h,rfl⟩) ((lookup a f _ _).mpr ⟨j,k,rfl⟩) b
  rintro ⟨bg,bounds,ord⟩
  refine ⟨?_,bg,?_,?_⟩
  · intro i
    have h := bounds i
    unfold lower upper at h
    omega
  · intro x n h
    obtain ⟨i,⟨vs,m,rfl⟩,rfl⟩ := (lookup a f x n).mp h
    have w := sandwich (a i).t (a i).docs vs m
    have l := (ends _ _ _ w.2).1
    have u := (ends _ _ _ w.1).2
    have b := bounds i
    unfold lower upper at b
    exact ⟨Nat.le_trans l (Nat.le_trans (Nat.le_max_right ..) b.1),
      Nat.le_trans (Nat.le_trans b.2 (Nat.min_le_right ..)) u⟩
  intro x n y m h k b
  obtain ⟨i,p,rfl⟩ := (lookup a f x n).mp h
  obtain ⟨j,q,rfl⟩ := (lookup a f y m).mp k
  exact ord i j ⟨x,y,p,q,b⟩

theorem joint105 (start : BookSameData.View z) :
    (∃ f, solution a r e xs zs f) ↔ background e xs zs ps ∧ safe a r := by
  simp only [exact105 _ _ _ _ _ start]
  constructor
  · rintro ⟨f,bg,ok⟩
    exact ⟨bg,fun i j p => Nat.le_trans (ok.1 i).1 (Nat.le_trans (along a r ok p) (ok.1 j).2)⟩
  rintro ⟨bg,h⟩
  obtain ⟨f,ok,_⟩ := (least a r).mp h
  exact ⟨f,bg,ok⟩

theorem conflict105 (start : BookSameData.View z) (bg : background e xs zs ps) :
    (¬ ∃ f, solution a r e xs zs f) ↔ ∃ i j, Path a r i j ∧ upper a j < lower a i := by
  rw [joint105 _ _ _ _ _ start,and_iff_right bg]
  constructor
  · intro h
    apply Classical.byContradiction
    exact fun k => h fun i j p => Nat.le_of_not_gt fun bad => k ⟨i,j,p,bad⟩
  rintro ⟨i,j,p,h⟩ ok
  exact Nat.not_lt_of_le (ok i j p) h

theorem join {i j k} (p : Path a r i j) (q : Path a r j k) : Path a r i k := by
  induction q with
  | here => exact p
  | step _ e ih => exact .step ih e

def allowed (i : I) (n : Nat) :=
  (∀ j, Path a r j i → lower a j ≤ n) ∧ (∀ j, Path a r i j → n ≤ upper a j)

theorem interval105 (start : BookSameData.View z) (i : I) (n : Nat) :
    (∃ f, solution a r e xs zs f ∧ f i = n) ↔
      background e xs zs ps ∧ safe a r ∧ allowed a r i n := by
  constructor
  · rintro ⟨f,h,rfl⟩
    obtain ⟨bg,ok⟩ := (exact105 _ _ _ _ _ start f).mp h
    exact ⟨bg,((joint105 _ _ _ _ _ start).mp ⟨f,h⟩).2,
      fun j p => Nat.le_trans (ok.1 j).1 (along a r ok p),
      fun j p => Nat.le_trans (along a r ok p) (ok.1 j).2⟩
  rintro ⟨bg,h,l,u⟩
  let bound := fun j m => (∀ k, Path a r k j → lower a k ≤ m) ∧ (Path a r i j → n ≤ m)
  have cap (j) : bound j (upper a j) := ⟨fun k p => h k j p,u j⟩
  let f := fun j => (BookSharedHistory.minimum _ _ (cap j)).choose
  have spec (j) : bound j (f j) ∧ ∀ m, bound j m → f j ≤ m :=
    (BookSharedHistory.minimum _ _ (cap j)).choose_spec
  refine ⟨f,(exact105 _ _ _ _ _ start f).mpr ⟨bg,?_,?_⟩,
    Nat.le_antisymm ((spec i).2 n ⟨l,fun _ => Nat.le_refl _⟩) ((spec i).1.2 (.here i))⟩
  · exact fun j => ⟨(spec j).1.1 j (.here j),(spec j).2 _ (cap j)⟩
  exact fun j k b => (spec j).2 _ ⟨fun t p => (spec k).1.1 t (.step p b),
    fun p => (spec k).1.2 (.step p b)⟩

open BookEditionsTests (doc dispute points base)
open BookSameData (minorFile firstDay bill)
inductive Slot where | left | middle | right deriving DecidableEq

def chain : Slot → Item minorFile payments9
  | .left => ⟨early,[doc 3 300 []],300,300⟩
  | .middle => ⟨early,dispute 300 500,0,500⟩
  | .right => ⟨early,[doc 3 500 []],200,200⟩

theorem chained : ¬ ∃ f, solution chain r bill [] points f := by
  apply (conflict105 _ _ _ _ _ firstDay base).mpr
  have x : sees chain .left (endpoint early (dispute 300 500) false) :=
    ⟨_,member _ false _,rfl⟩
  have y : sees chain .right (endpoint early (dispute 300 500) true) :=
    ⟨_,member _ true _,rfl⟩
  have m (b) : sees chain .middle (endpoint early (dispute 300 500) b) :=
    ⟨_,member _ b _,rfl⟩
  have p : edge chain r .left .middle := ⟨_,_,x,m false,refl r _⟩
  have q : edge chain r .middle .right := ⟨_,_,m true,y,refl r _⟩
  exact ⟨.left,.right,.step (.step (.here _) p) q,show 200 < 300 by decide⟩

theorem pairsPass :
    robust bill [] points .common (requested (z := minorFile) (ps := payments9)
      [(early,(chain .left).docs,300),(early,(chain .middle).docs,300)]) ∧
    robust bill [] points .common (requested (z := minorFile) (ps := payments9)
      [(early,(chain .middle).docs,200),(early,(chain .right).docs,200)]) ∧
    robust bill [] points .common (requested (z := minorFile) (ps := payments9)
      [(early,(chain .left).docs,300),(early,(chain .right).docs,200)]) := by
  simp only [←BookEditionsCase.decision105 _ _ _ _ firstDay]
  decide

def linked (i j : I) : Bool :=
  (alternatives (a i).t.day (a i).docs).any fun v =>
  (alternatives (a j).t.day (a j).docs).any fun w =>
    decide (below r (reading (a i).t v) (reading (a j).t w))

theorem linked_iff (i j : I) : linked a r i j = true ↔ edge a r i j := by
  simp only [linked,List.any_eq_true,decide_eq_true_iff]
  constructor
  · rintro ⟨v,h,w,k,b⟩
    exact ⟨_,_,⟨v,h,rfl⟩,⟨w,k,rfl⟩,b⟩
  rintro ⟨_,_,⟨v,h,rfl⟩,⟨w,k,rfl⟩,b⟩
  exact ⟨v,h,w,k,b⟩

variable [DecidableEq I]
def reach : List I → I → I → Bool
  | [], i, j => decide (i = j) || linked a r i j
  | k::ks, i, j => reach ks i j || (reach ks i k && reach ks k j)

theorem sound (ks : List I) (i j : I) (h : reach a r ks i j = true) : Path a r i j := by
  induction ks generalizing i j with
  | nil =>
    simp only [reach,Bool.or_eq_true,decide_eq_true_iff,linked_iff] at h
    rcases h with rfl|e
    · exact .here _
    exact .step (.here _) e
  | cons k ks ih =>
    rw [reach,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with x|⟨x,y⟩
    · exact ih _ _ x
    exact join _ _ (ih _ _ x) (ih _ _ y)

theorem via (ks : List I) (i j k : I) (hit : k ∈ ks)
    (x : reach a r ks i k = true) (y : reach a r ks k j = true) :
    reach a r ks i j = true := by
  induction ks generalizing i j with
  | nil => cases hit
  | cons t ts ih =>
    simp only [reach,Bool.or_eq_true,Bool.and_eq_true] at x y ⊢
    rcases List.mem_cons.mp hit with eq|mem
    · subst t
      exact .inr ⟨x.elim id And.left,y.elim id And.right⟩
    rcases x with h|⟨b,h⟩ <;> rcases y with g|⟨g,c⟩
    · exact .inl (ih _ _ mem h g)
    · exact .inr ⟨ih _ _ mem h g,c⟩
    · exact .inr ⟨b,ih _ _ mem h g⟩
    exact .inr ⟨b,c⟩

theorem complete (ks : List I) (all : ∀ i, i ∈ ks) (i j : I) (p : Path a r i j) :
    reach a r ks i j = true := by
  have direct (x y : I) (h : x = y ∨ edge a r x y) : reach a r ks x y = true := by
    clear all
    induction ks with
    | nil => simpa only [reach,Bool.or_eq_true,decide_eq_true_iff,linked_iff]
    | cons t ts ih => exact Bool.or_eq_true _ _ |>.mpr (.inl ih)
  induction p with
  | here => exact direct _ _ (.inl rfl)
  | step _ b ih => exact via _ _ _ _ _ _ (all _) ih (direct _ _ (.inr b))

def test (ks : List I) :=
  ks.all fun i => ks.all fun j => !(reach a r ks i j) || decide (lower a i ≤ upper a j)

theorem decision105 (ks : List I) (all : ∀ i, i ∈ ks)
    (start : BookSameData.View z) (bg : background e xs zs ps) :
    test a r ks = true ↔ ∃ f, solution a r e xs zs f := by
  rw [joint105 _ _ _ _ _ start,and_iff_right bg]
  simp only [test,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true,decide_eq_true_iff]
  constructor
  · intro h i j p
    have b := h i (all i) j (all j)
    simpa [complete a r ks all i j p] using b
  intro h i _ j _
  cases b : reach a r ks i j with
  | false => exact .inl rfl
  | true => exact .inr (h i j (sound _ _ _ _ _ b))

theorem rejects : test chain .common [.left,.middle,.right] = false := by
  apply Bool.eq_false_iff.mpr
  exact fun h => chained .common ((decision105 chain .common bill [] points _
    (by intro i; cases i <;> simp) firstDay base).mp h)

end Obligations.Audit.BookPaths
