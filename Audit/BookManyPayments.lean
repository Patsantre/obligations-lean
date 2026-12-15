import Audit.BookAcrossWitness
namespace Obligations.Audit.BookManyPayments
open BookAcrossPayments BookAfterCut
open BookSameData (Facts Expenses)
open SuretyConsistency (FilingBounds)
open PaymentComponents (Debt)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {I : Type} {z : Facts} {d : Debt}

structure Request (z : Facts) (d : Debt) where
  versions : Review z d
  low : Nat
  high : Nat

variable (r : Policy) (p : Prior z d) (a : I → Request z d)
def sees (i : I) := current (a i).versions
def edge (i j : I) :=
  ∃ x y, sees a i x ∧ sees a j y ∧ below r x y
def lower (i : I) (k : Nat) :=
  k = (a i).low ∨ lowerRule r p (a i).versions k
def upper (i : I) (k : Nat) :=
  k = (a i).high ∨ upperRule r p (a i).versions k

def asks (f : I → Nat) : Query := fun x n =>
  priorKeys p x n ∨ ∃ i, sees a i x ∧ n = f i
def fits (f : I → Nat) :=
  (∀ i k, lower r p a i k → k ≤ f i) ∧ (∀ i k, upper r p a i k → f i ≤ k) ∧
  ∀ i j, edge r a i j → f i ≤ f j

variable (e : Expenses) (rows : List BookShareHistory.Row) (points : List BookBeneficiary.Point)
def base := BookNetReceipts.linked d z ∧ background e rows points ∧ coherent r (priorKeys p)
def solves (f : I → Nat) :=
  BookNetReceipts.linked d z ∧
  (∀ i, (a i).low ≤ f i ∧ f i ≤ (a i).high) ∧
  (∀ v : Version z d, ∀ day,
    Security.totalBy (BookAfterCutOrder.loan z (BookNetReceipts.post d v.receipts) day).payments day +
      (BookNetReceipts.balance d day v.receipts).principal =
      Security.totalBy (BookAfterCutOrder.past z).payments day + d.principal) ∧
  possible z e rows points r (asks p a f)

theorem unpack (f : I → Nat) :
    coherent r (asks p a f) ↔ coherent r (priorKeys p) ∧
      (∀ i, permittedBy r p (a i).versions (f i)) ∧ ∀ i j, edge r a i j → f i ≤ f j := by
  constructor
  · rintro ⟨v,h⟩
    refine ⟨⟨fun x m b => v x m (.inl b),fun x m y n b c => h x m y n (.inl b) (.inl c)⟩,?_,?_⟩
    · intro i
      exact ⟨fun x b => v x _ (.inr ⟨i,b,rfl⟩),
        fun x y n b c => h x n y _ (.inl b) (.inr ⟨i,c,rfl⟩),
        fun x y n b c => h x _ y n (.inr ⟨i,b,rfl⟩) (.inl c)⟩
    rintro i j ⟨x,y,b,c,k⟩
    exact h x _ y _ (.inr ⟨i,b,rfl⟩) (.inr ⟨j,c,rfl⟩) k
  rintro ⟨⟨v,h⟩,each,ord⟩
  constructor
  · rintro x n (b|⟨i,b,rfl⟩)
    · exact v x n b
    exact (each i).1 x b
  rintro x n y m (b|⟨i,b,rfl⟩) (c|⟨j,c,rfl⟩) k
  · exact h x n y m b c k
  · exact (each j).2.1 x y n b c k
  · exact (each i).2.2 x y m b c k
  exact ord i j ⟨x,y,b,c,k⟩

theorem exact105 (start : BookSameData.View z) (f : I → Nat) :
    solves r p a e rows points f ↔ base r p e rows points ∧ fits r p a f := by
  have valid : ∀ x m, asks p a f x m → usable x := by
    rintro x m (⟨v,_,h⟩|⟨_,⟨v,_,h⟩,_⟩) <;> exact validKey v _ h
  rw [solves,joint105 _ _ _ _ _ start _ valid,unpack]
  simp only [limits]
  constructor
  · rintro ⟨link,b,_,bg,prior,u,ord⟩
    refine ⟨⟨link,bg,prior⟩,?_,?_,ord⟩
    · rintro i k (rfl|q)
      · exact (b i).1
      exact (u i).1 _ q
    rintro i k (rfl|q)
    · exact (b i).2
    exact (u i).2 _ q
  rintro ⟨⟨link,bg,prior⟩,l,u,ord⟩
  exact ⟨link,fun i => ⟨l i _ (.inl rfl),u i _ (.inl rfl)⟩,
    fun v day => BookNetReceipts.posted _ _ day z v.ordered,bg,prior,
    fun i => ⟨fun k h => l i k (.inr h),fun k h => u i k (.inr h)⟩,ord⟩

inductive Path : I → I → Prop
  | here (i) : Path i i
  | step {i j k} : Path i j → edge r a j k → Path i k

def safe := ∀ i j, Path r a i j → ∀ l u, lower r p a i l → upper r p a j u → l ≤ u

theorem along {f : I → Nat} (ok : fits r p a f) {i j} (path : Path r a i j) : f i ≤ f j := by
  induction path with
  | here => exact Nat.le_refl _
  | step _ b ih => exact Nat.le_trans ih (ok.2.2 _ _ b)

theorem least : safe r p a ↔ ∃ f, fits r p a f ∧ ∀ g, fits r p a g → ∀ i, f i ≤ g i := by
  constructor
  · intro h
    let bound := fun j n => ∀ i, Path r a i j → ∀ l, lower r p a i l → l ≤ n
    have cap (j) : bound j (a j).high := fun i t l k => h i j t l _ k (.inl rfl)
    let f := fun j => (BookSharedHistory.minimum _ _ (cap j)).choose
    have spec (j) : bound j (f j) ∧ ∀ n, bound j n → f j ≤ n :=
      (BookSharedHistory.minimum _ _ (cap j)).choose_spec
    refine ⟨f,⟨fun i => (spec i).1 i (.here i),?_,?_⟩,?_⟩
    · exact fun j u b => (spec j).2 u fun i t l k => h i j t l u k b
    · exact fun i j b => (spec i).2 _ fun k t => (spec j).1 k (.step t b)
    exact fun g ok j => (spec j).2 _ fun i t l k => Nat.le_trans (ok.1 i l k) (along r p a ok t)
  rintro ⟨f,ok,_⟩ i j t l u b c
  exact Nat.le_trans (ok.1 i l b) (Nat.le_trans (along r p a ok t) (ok.2.1 j u c))

theorem many105 (start : BookSameData.View z) :
    (∃ f, solves r p a e rows points f) ↔ base r p e rows points ∧ safe r p a := by
  simp only [exact105 _ _ _ _ _ _ start]
  constructor
  · rintro ⟨f,bg,ok⟩
    exact ⟨bg,fun i j t l u b c =>
      Nat.le_trans (ok.1 i l b) (Nat.le_trans (along r p a ok t) (ok.2.1 j u c))⟩
  rintro ⟨bg,h⟩
  obtain ⟨f,ok,_⟩ := (least r p a).mp h
  exact ⟨f,bg,ok⟩

theorem join {i j k} (h : Path r a i j) (g : Path r a j k) : Path r a i k := by
  induction g with
  | here => exact h
  | step _ b ih => exact .step ih b

def allowed (i : I) (n : Nat) :=
  (∀ j, Path r a j i → ∀ l, lower r p a j l → l ≤ n) ∧
  (∀ j, Path r a i j → ∀ u, upper r p a j u → n ≤ u)

def respects (q : I → Nat → Prop) (f : I → Nat) := ∀ i n, q i n → f i = n

theorem extend105 (start : BookSameData.View z) (q : I → Nat → Prop) :
    (∃ f, solves r p a e rows points f ∧ respects q f) ↔
    base r p e rows points ∧ safe r p a ∧
    (∀ i n, q i n → allowed r p a i n) ∧
    ∀ i j n m, q i n → q j m → Path r a i j → n ≤ m := by
  constructor
  · rintro ⟨f,h,hits⟩
    obtain ⟨bg,ok⟩ := (exact105 _ _ _ _ _ _ start _).mp h
    refine ⟨bg,((many105 _ _ _ _ _ _ start).mp ⟨f,h⟩).2,?_,?_⟩
    · intro i n hit
      rw [←hits i n hit]
      exact ⟨fun j t l b => Nat.le_trans (ok.1 j l b) (along r p a ok t),
        fun j t u b => Nat.le_trans (along r p a ok t) (ok.2.1 j u b)⟩
    intro i j n m b c t
    rw [←hits i n b,←hits j m c]
    exact along r p a ok t
  rintro ⟨bg,h,within,ord⟩
  let bound := fun j n => ∀ i, Path r a i j → ∀ l, lower r p a i l ∨ q i l → l ≤ n
  have top (j u) (b : upper r p a j u) : bound j u := by
    rintro i t l (k|k)
    · exact h i j t l u k b
    exact (within i l k).2 j t u b
  have cap (j) := top j _ (.inl rfl)
  let f := fun j => (BookSharedHistory.minimum _ _ (cap j)).choose
  have spec (j) : bound j (f j) ∧ ∀ n, bound j n → f j ≤ n :=
    (BookSharedHistory.minimum _ _ (cap j)).choose_spec
  refine ⟨f,(exact105 _ _ _ _ _ _ start f).mpr ⟨bg,?_,?_,?_⟩,?_⟩
  · exact fun i l b => (spec i).1 i (.here i) l (.inl b)
  · exact fun j u b => (spec j).2 u (top j u b)
  · exact fun i j b => (spec i).2 _ fun k t => (spec j).1 k (.step t b)
  intro i n hit
  apply Nat.le_antisymm _ ((spec i).1 i (.here i) n (.inr hit))
  apply (spec i).2
  rintro j t l (b|b)
  · exact (within i n hit).1 j t l b
  exact ord j i l n b hit t

theorem interval105 (start : BookSameData.View z) (i : I) (n : Nat) :
    (∃ f, solves r p a e rows points f ∧ f i = n) ↔
    base r p e rows points ∧ safe r p a ∧ allowed r p a i n := by
  have t := extend105 r p a e rows points start (fun j m => j = i ∧ m = n)
  constructor
  · rintro ⟨f,h,k⟩
    obtain ⟨b,s,w,_⟩ := t.mp ⟨f,h,by rintro _ _ ⟨rfl,rfl⟩;exact k⟩
    exact ⟨b,s,w i n ⟨rfl,rfl⟩⟩
  rintro ⟨b,s,w⟩
  obtain ⟨f,h,k⟩ := t.mpr ⟨b,s,by rintro _ _ ⟨rfl,rfl⟩;exact w,
    by rintro _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩ _;exact Nat.le_refl _⟩
  exact ⟨f,h,k i n ⟨rfl,rfl⟩⟩

theorem conflict105 (start : BookSameData.View z) (bg : base r p e rows points) :
    (¬ ∃ f, solves r p a e rows points f) ↔
      ∃ i j, Path r a i j ∧ ∃ l u, lower r p a i l ∧ upper r p a j u ∧ u < l := by
  rw [many105 _ _ _ _ _ _ start,and_iff_right bg]
  constructor
  · intro no
    apply Classical.byContradiction
    exact fun k => no fun i j t l u b c => Nat.le_of_not_gt fun bad => k ⟨i,j,t,l,u,b,c,bad⟩
  rintro ⟨i,j,t,l,u,b,c,h⟩ ok
  exact Nat.not_lt_of_le (ok i j t l u b c) h

end Obligations.Audit.BookManyPayments
