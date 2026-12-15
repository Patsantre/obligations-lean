import Audit.BookInsideCase
import Audit.BookSharedHistoryCurve
namespace Obligations.Audit.BookAfterCut
open SuretyConsistency (FilingBounds)
open BookEffective (legal)
open BookSameData (Choice)
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

inductive Policy where | common | ordered

def below : Policy → FilingBounds → FilingBounds → Prop
  | .common, x, y => x = y
  | .ordered, x, y => x.collectible ≤ y.collectible ∧ x.lower ≤ y.lower ∧
      x.upper ≤ y.upper ∧ x.concurrent ≤ y.concurrent

instance (r : Policy) (x y : FilingBounds) : Decidable (below r x y) := by
  cases r with
  | common =>
    by_cases h : x.collectible = y.collectible ∧ x.lower = y.lower ∧
        x.upper = y.upper ∧ x.concurrent = y.concurrent
    · exact isTrue (by cases x; cases y; exact FilingBounds.mk.injEq .. |>.mpr h)
    · exact isFalse (by intro e; change x = y at e; subst y; exact h ⟨rfl,rfl,rfl,rfl⟩)
  | ordered => unfold below; infer_instance

def lo (d : FilingBounds) := min d.collectible d.lower
def hi (d : FilingBounds) := min d.collectible (d.upper + d.concurrent)
def usable (d : FilingBounds) := lo d ≤ hi d
def follows (r : Policy) (f : Choice) :=
  ∀ x y, usable x → usable y → below r x y → f x ≤ f y
def total (f : Choice) := ∀ d, usable d → legal d (f d)
abbrev Query := FilingBounds → Nat → Prop
def coherent (r : Policy) (q : Query) :=
  (∀ x n, q x n → legal x n) ∧ ∀ x n y m, q x n → q y m → below r x y → n ≤ m

variable (r : Policy)
theorem refl (x : FilingBounds) : below r x x := by
  cases r <;> simp [below]

theorem trans (x y z : FilingBounds) (a : below r x y) (b : below r y z) : below r x z := by
  cases r <;> simp only [below] at * <;> first | exact a.trans b | omega

theorem ends (x y : FilingBounds) (a : below r x y) : lo x ≤ lo y ∧ hi x ≤ hi y := by
  cases r <;> simp only [below,lo,hi] at * <;> first | (subst x; simp) | omega

def limit (q : Query) (d : FilingBounds) (a : Nat) :=
  lo d ≤ a ∧ ∀ x n, q x n → below r x d → n ≤ a

theorem extend (q : Query) (reachable : ∀ x n, q x n → usable x) :
    coherent r q ↔ ∃ f, total f ∧ follows r f ∧ ∀ x n, q x n → f x = n := by
  constructor
  · rintro ⟨ok,order⟩
    have cap (d : FilingBounds) : limit r q d (max (lo d) (hi d)) := by
      refine ⟨Nat.le_max_left ..,?_⟩
      intro x n h a
      exact Nat.le_trans (ok x n h).2 (Nat.le_trans (ends r x d a).2 (Nat.le_max_right ..))
    let f := fun d => (BookSharedHistory.minimum _ _ (cap d)).choose
    have spec (d) : limit r q d (f d) ∧ ∀ k, limit r q d k → f d ≤ k :=
      (BookSharedHistory.minimum _ _ (cap d)).choose_spec
    refine ⟨f,?_,?_,?_⟩
    · intro d hd
      have a := (spec d).2 _ (cap d)
      rw [Nat.max_eq_right hd] at a
      exact ⟨(spec d).1.1,a⟩
    · intro x y _ _ b
      apply (spec x).2
      exact ⟨Nat.le_trans (ends r x y b).1 (spec y).1.1,fun t n h k =>
        (spec y).1.2 t n h (trans r t x y k b)⟩
    intro x n h
    exact Nat.le_antisymm ((spec x).2 n ⟨(ok x n h).1,fun t m g => order t m x n g h⟩)
      ((spec x).1.2 x n h (refl r x))
  rintro ⟨f,t,ord,e⟩
  constructor
  · intro x n h
    rw [←e x n h]
    exact t x (reachable x n h)
  intro x n y m h k a
  rw [←e x n h,←e y m k]
  exact ord x y (reachable x n h) (reachable y m k) a


open BookFill.ChargeTests BookSameData BookChronology Surety
open BookAuthorArchive (Journal)
open RecipientPayment (AmountOnDay)
abbrev History := List AmountOnDay

def visible (payments : History) (d : Nat) :=
  payments.filter fun a => decide (endDate.day < a.day ∧ a.day ≤ d)

def book (z : Facts) (payments : History) (d : Nat) :=
  let past := ledger z
  let loan := past.file.loan
  {past with file := {past.file with loan := {loan with payments := visible payments d ++ loan.payments}}}

def fresh (payments : History) := ∀ a ∈ payments, endDate.day < a.day

structure Day (z : Facts) (payments : History) where
  day : Nat
  amount : Nat
  afterCut : endDate.day ≤ day
  actual : (book z payments day).file.collectiblePrincipal day limited.demand none limited.imputation = .ok amount

variable {z : Facts} {payments : History}

def key (d : Day z payments) (xs : Journal) :=
  (docket (book z payments d.day) endDate d.day d.amount xs).history

theorem reachable (d : Day z payments) (xs : Journal) : usable (key d xs) := by
  exact (BookChronology.range endDate d.day d.amount _ _).mp
    (endpoints endDate d.day d.amount _ (summary_ok (book z payments d.day) endDate d.day xs).2).1 |>.2

theorem original (z : Facts) (payments : History) (d : Nat) (h : d ≤ endDate.day) :
    book z payments d = ledger z := by
  have e : visible payments d = [] := by
    unfold visible
    induction payments with
    | nil => rfl
    | cons a xs ih =>
      have no : ¬(endDate.day < a.day ∧ a.day ≤ d) := by omega
      simp [List.filter,no] at ih ⊢
      exact ih
  unfold book
  rw [e]
  rfl

theorem amountUnique (t u : Day z payments) (eq : t.day = u.day) : t.amount = u.amount := by
  have h := t.actual
  rw [eq] at h
  exact Except.ok.inj (h.symm.trans u.actual)

abbrev Wants (z : Facts) (payments : History) := Day z payments → Journal → Nat → Prop
def project (q : Wants z payments) : Query :=
  fun x n => ∃ t xs, q t xs n ∧ key t xs = x

def realizes (q : Wants z payments) (f : Choice) :=
  ∀ t xs n, q t xs n → f (key t xs) = n

theorem exact (q : Wants z payments) :
    coherent r (project q) ↔ ∃ f, total f ∧ follows r f ∧ realizes q f := by
  have valid : ∀ x n, project q x n → usable x := by
    rintro _ _ ⟨t,xs,_,rfl⟩
    exact reachable t xs
  rw [extend r _ valid]
  apply exists_congr
  intro f
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · exact fun h t xs n a => h _ n ⟨t,xs,a,rfl⟩
  rintro h _ n ⟨t,xs,a,rfl⟩
  exact h t xs n a

abbrev Batch (z : Facts) (payments : History) := List (Day z payments × Journal × Nat)
def asks (ts : Batch z payments) : Wants z payments := fun t xs n => (t,xs,n) ∈ ts
def test (ts : Batch z payments) : Bool :=
  ts.all fun x => decide (legal (key x.1 x.2.1) x.2.2) &&
    ts.all fun y => decide (below r (key x.1 x.2.1) (key y.1 y.2.1) → x.2.2 ≤ y.2.2)

theorem test_iff (ts : Batch z payments) : test r ts = true ↔ coherent r (project (asks ts)) := by
  simp only [test,List.all_eq_true,Bool.and_eq_true,decide_eq_true_iff]
  constructor
  · intro ok
    constructor
    · rintro _ n ⟨t,xs,h,rfl⟩
      exact (ok (t,xs,n) h).1
    rintro _ n _ m ⟨t,xs,h,rfl⟩ ⟨u,ys,k,rfl⟩
    exact (ok (t,xs,n) h).2 (u,ys,m) k
  rintro h ⟨t,xs,n⟩ hx
  refine ⟨h.1 _ n ⟨t,xs,hx,rfl⟩,?_⟩
  rintro ⟨u,ys,m⟩ hy
  exact h.2 _ n _ m ⟨t,xs,hx,rfl⟩ ⟨u,ys,hy,rfl⟩


def payments9 : History := [⟨9,400⟩]
def early : Day minorFile payments9 := ⟨8,500,by decide,rfl⟩
def late : Day minorFile payments9 := ⟨9,300,by decide,rfl⟩

structure Revision where
  initial : Filing String String
  learned : Nat
  amended : Nat

def version (d : Nat) (a : Revision) : Filing String String :=
  if a.learned ≤ d then {a.initial with principalClaimed := a.amended} else a.initial

def journal (d : Nat) (docs : List Revision) := docs.map (version d)

theorem history (d : Nat) (docs : List Revision) :
    (journal d docs).length = docs.length ∧
    (journal d docs).map (·.atTime) = docs.map (·.initial.atTime) := by
  induction docs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    have eq : (version d a).atTime = a.initial.atTime := by unfold version; split <;> rfl
    change ((version d a :: journal d xs).length = _ ∧
      (version d a :: journal d xs).map _ = _)
    simp only [List.length_cons,List.map_cons,eq,ih.1,ih.2]
    exact ⟨trivial,trivial⟩

def revised (day learned n m : Nat) : Revision :=
  ⟨{suit with atTime := ⟨day,0⟩,principalClaimed := n},learned,m⟩

def requests (a : Revision) (n m : Nat) : Batch minorFile payments9 :=
  [(early,journal early.day [a],n),(late,journal late.day [a],m)]

theorem amounts :
    key early (claim 3 700 true) = ⟨500,400,700,0⟩ ∧
    key late (claim 3 700 true) = ⟨300,0,700,0⟩ ∧
    key late (journal 9 [revised 3 9 700 200]) = ⟨300,0,200,0⟩ :=
  ⟨rfl,rfl,rfl⟩

theorem divergence :
    test .common (requests (revised 7 10 700 700) 0 300) = true ∧
    test .ordered (requests (revised 7 10 700 700) 0 300) = false ∧
    test .ordered (requests (revised 7 10 700 700) 500 300) = true := by decide

end Obligations.Audit.BookAfterCut
