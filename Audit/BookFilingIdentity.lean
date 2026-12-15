import Audit.BookManyCompact
import Audit.BookBandsCoverage
namespace Obligations.Audit.BookFilingIdentity
open Surety.Deadline
open BookAfterCut
open BookSameData (Facts Choice)
open BookFill.ChargeTests (endDate)
open SuretyConsistency (FilingBounds)
open BookEffective (legal)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

abbrev Action := Submission String String

def brief (x : Action) : BookAuthorArchive.Journal :=
  match x.procedure with
  | .ordinary route => [⟨x.debt,x.undertaking,x.claimant,x.respondent,
      ⟨x.filedOn,x.withinDay.getD endDate.withinDay⟩,route,x.portion.past - x.portion.first⟩]
  | _ => []

structure File (z : Facts) where
  ps : History
  clean : fresh ps
  t : Day z ps
  window : Window
  filings : List Action

variable {z : Facts} (c : File z)
def unpaid : Band :=
  ⟨BookAfterCutOrder.paid z c.ps c.t.day,(BookAfterCutOrder.past z).principal⟩

def detailed (xs : List Action) :=
  let f := (book z c.ps c.t.day).file
  protection f.terms f.loan.id 1 .principal (unpaid c) c.window c.t.day xs (some endDate)

def raw (xs : List Action) := key c.t (xs.bind brief)
def short := raw c c.filings
def firm := min c.t.amount (detailed c c.filings).confirmed
def potential := min c.t.amount (BookBands.upper (detailed c c.filings))
def bottom := max (lo (short c)) (firm c)
def top := min (hi (short c)) (potential c)
def consistent := bottom c ≤ top c
def includes := lo (short c) ≤ firm c ∧ potential c ≤ hi (short c)

def agrees (n : Nat) := legal (short c) n ∧ firm c ≤ n ∧ n ≤ potential c

theorem range (n : Nat) : agrees c n ↔ bottom c ≤ n ∧ n ≤ top c := by
  change ((lo (short c) ≤ n ∧ n ≤ hi (short c)) ∧ firm c ≤ n ∧ n ≤ potential c) ↔ _
  unfold bottom top
  omega

theorem briefUsable : usable (short c) := reachable c.t _

theorem detailUsable : firm c ≤ potential c := by
  unfold firm potential BookBands.upper
  omega

theorem full (h : includes c) : bottom c = firm c ∧ top c = potential c :=
  ⟨Nat.max_eq_right h.1,Nat.min_eq_right h.2⟩

theorem nonempty (h : includes c) : consistent c := by
  rw [consistent,(full c h).1,(full c h).2]
  exact detailUsable c

def localCheck (x : Action) :=
  BookBands.within c.t.amount (BookChronology.summaryOf (book z c.ps c.t.day) endDate c.t.day
    (brief x)) (detailed c [x])

theorem allRows (direct : ∀ x ∈ c.filings, BookBands.direct x)
    (ok : ∀ x ∈ c.filings, localCheck c x) : includes c := by
  let f := (book z c.ps c.t.day).file
  exact BookBands.all_lists f.terms f.loan.id 1 .principal c.window c.t.day endDate c.filings
    (unpaid c) (book z c.ps c.t.day) c.t.amount brief c.t.afterCut direct ok

theorem sameEvidence (xs ys : List Action) (same : ∀ x, x ∈ xs ↔ x ∈ ys) :
    detailed c xs = detailed c ys := by
  let f := (book z c.ps c.t.day).file
  exact BookBands.same_submissions f.terms f.loan.id 1 .principal c.window c.t.day
    (some endDate) xs (unpaid c) ys same

theorem duplicate (x : Action) (xs : List Action) :
    detailed c (x::x::xs) = detailed c (x::xs) :=
  sameEvidence _ _ _ (by intro a; simp only [List.mem_cons,←or_assoc,or_self])

def chooseAt (n : Nat) : Choice := fun x => max (lo x) (min n (hi x))

theorem totalChoice (n : Nat) : total (chooseAt n) := by
  intro x h
  change lo x ≤ max (lo x) (min n (hi x)) ∧ max (lo x) (min n (hi x)) ≤ hi x
  unfold usable at h
  omega

theorem orderChoice (r : Policy) (n : Nat) : follows r (chooseAt n) := by
  intro x y _ _ h
  have b := ends r x y h
  unfold chooseAt
  omega

theorem chooseExact {n : Nat} (h : agrees c n) : chooseAt n (short c) = n := by
  have l : lo (short c) ≤ n := h.1.1
  have u : n ≤ hi (short c) := h.1.2
  unfold chooseAt
  omega

variable (r : Policy) (scope : File z → Prop)

def flat (f : Choice) :=
  total f ∧ follows r f ∧ ∀ c, scope c → agrees c (f (short c))

def comparable :=
  ∀ a b, scope a → scope b → below r (short a) (short b) → bottom a ≤ top b

theorem compress :
    (∃ f, flat r scope f) ↔ comparable r scope := by
  constructor
  · rintro ⟨f,_,ord,keep⟩ a b ha hb k
    exact Nat.le_trans ((range a _).mp (keep a ha)).1
      (Nat.le_trans (ord _ _ (briefUsable a) (briefUsable b) k) ((range b _).mp (keep b hb)).2)
  intro h
  let bound := fun x n => lo x ≤ n ∧ ∀ a, scope a → below r (short a) x → bottom a ≤ n
  have cap (x) : bound x (max (lo x) (hi x)) := by
    refine ⟨Nat.le_max_left ..,?_⟩
    intro a ha k
    have v := h a a ha ha (BookAfterCut.refl r _)
    have u := (ends r _ _ k).2
    unfold top at v
    omega
  let f := fun x => (BookSharedHistory.minimum _ _ (cap x)).choose
  have spec (x) : bound x (f x) ∧ ∀ n, bound x n → f x ≤ n :=
    (BookSharedHistory.minimum _ _ (cap x)).choose_spec
  refine ⟨f,?_,?_,?_⟩
  · intro x hx
    have b := (spec x).2 _ (cap x)
    rw [Nat.max_eq_right hx] at b
    exact ⟨(spec x).1.1,b⟩
  · intro x y _ _ k
    exact (spec x).2 _ ⟨Nat.le_trans (ends r _ _ k).1 (spec y).1.1,
      fun a ha t => (spec y).1.2 a ha (BookAfterCut.trans r _ _ _ t k)⟩
  intro a ha
  apply (range a _).mpr
  refine ⟨(spec _).1.2 a ha (BookAfterCut.refl r _),(spec _).2 _ ⟨?_,fun b hb k => h b a hb ha k⟩⟩
  exact Nat.le_trans (Nat.le_max_left ..) (h a a ha ha (BookAfterCut.refl r _))

theorem incompatible :
    (¬ ∃ f, flat r scope f) ↔
    ∃ a b, scope a ∧ scope b ∧ below r (short a) (short b) ∧ top b < bottom a := by
  rw [compress]
  constructor
  · intro no
    apply Classical.byContradiction
    exact fun bad => no fun a b ha hb k =>
      Nat.le_of_not_gt fun u => bad ⟨a,b,ha,hb,k,u⟩
  rintro ⟨a,b,ha,hb,k,u⟩ h
  exact Nat.not_lt_of_le (h a b ha hb k) u

def respond (f : File z → Choice) :=
  (∀ c, total (f c) ∧ follows r (f c)) ∧
  (∀ c, scope c → agrees c (f c (short c))) ∧
  ∀ a b, scope a → scope b → bottom a = bottom b → top a = top b →
    f a = f b ∧ f a (short a) = f b (short b)


def target (n : Nat) := max (bottom c) (min n (top c))
def guide (n : Nat) (v : File z) := chooseAt (target v n)

theorem hit (h : consistent c) (n : Nat) :
    agrees c (target c n) ∧ guide n c (short c) = target c n := by
  have b : agrees c (target c n) := by
    rw [range]
    unfold target
    unfold consistent at h
    omega
  exact ⟨b,chooseExact c b⟩

theorem guides (h : ∀ v, scope v → consistent v) (n : Nat) : respond r scope (guide n) := by
  refine ⟨fun _ => ⟨totalChoice _,orderChoice _ _⟩,?_,?_⟩
  · intro v b
    rw [(hit v (h v b) n).2]
    exact (hit v (h v b) n).1
  intro a b ha hb l u
  have eq : target a n = target b n := by unfold target; rw [l,u]
  exact ⟨congrArg chooseAt eq, (hit a (h a ha) n).2.trans
    (eq.trans (hit b (h b hb) n).2.symm)⟩

theorem refined :
    (∃ f, respond r scope f) ↔ ∀ v, scope v → consistent v := by
  constructor
  · rintro ⟨f,_,ok,_⟩ v h
    obtain ⟨l,u⟩ := (range v _).mp (ok v h)
    exact Nat.le_trans l u
  exact fun h => ⟨_,guides _ _ h 0⟩

theorem pinned (n : Nat) (ok : agrees c n) : guide n c (short c) = n := by
  obtain ⟨l,u⟩ := (range c n).mp ok
  have t : target c n = n := by unfold target; omega
  rw [guide,t,chooseExact c ok]

end Obligations.Audit.BookFilingIdentity
