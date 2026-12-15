import Audit.BookCutPosition
namespace Obligations.Audit.BookCutJoint
open BookCutPosition BookFilingIdentity BookFilingFamily BookAfterCut
open BookSameData (minorFile View Expenses)
open BookAcrossPayments (background outcome)
open BookAcrossWitness (noneRequired)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

structure Observation where
  file : File minorFile
  time : 7 ≤ file.window.last
  lower : Nat
  upper : Nat

variable (s : HistoryAtCut) {I : Type} (obs : I → Observation)
def fits (o : Observation) (k : Nat) :=
  o.lower ≤ value o.file s k ∧ value o.file s k ≤ o.upper

def pairwise := ∀ i j, ∃ k ≤ s.disputed.length, fits s (obs i) k ∧ fits s (obs j) k

theorem pairTest :
    (∃ k ≤ s.disputed.length, ∀ i, fits s (obs i) k) ↔ pairwise s obs := by
  constructor
  · rintro ⟨k,h,f⟩ i j
    exact ⟨k,h,f i,f j⟩
  intro pairs
  let L := fun k => ∀ i, (obs i).lower ≤ value (obs i).file s k
  have last : L s.disputed.length := by
    intro i
    obtain ⟨k,h,a,_⟩ := pairs i i
    exact Nat.le_trans a.1 (mono _ _ _ _ h)
  have step : ∀ n ≤ s.disputed.length, L n → ∃ k ≤ n, ∀ i, fits s (obs i) k := by
    intro n
    induction n with
    | zero =>
      intro _ h
      refine ⟨0,Nat.le_refl _,fun i => ⟨h i,?_⟩⟩
      obtain ⟨k,_,a,_⟩ := pairs i i
      exact Nat.le_trans (mono _ _ _ _ (Nat.zero_le k)) a.2
    | succ n ih =>
      intro b h
      by_cases p : L n
      · obtain ⟨k,u,f⟩ := ih (by omega) p
        exact ⟨k,by omega,f⟩
      refine ⟨n+1,Nat.le_refl _,fun j => ⟨h j,?_⟩⟩
      apply Classical.byContradiction
      intro bad
      apply p
      intro i
      obtain ⟨k,_,a,d⟩ := pairs i j
      by_cases small : k ≤ n
      · exact Nat.le_trans a.1 (mono _ _ _ _ small)
      exact False.elim (bad (Nat.le_trans (mono _ _ _ k (by omega)) d.2))
  exact step _ (Nat.le_refl _) last

variable (e : Expenses) (xs : List BookShareHistory.Row) (zs : List BookBeneficiary.Point) (r : Policy)

def realized (core : Core) (o : Observation) (k : Nat) :=
  let n := value o.file s k
  let v := view o.file s
  let g := guide n v
  agrees v n ∧ g (short v) = n ∧ outcome minorFile e xs zs r noneRequired
    ⟨core.schedule,g,core.guarantor,core.principal⟩

theorem realizedAt (core : Core) (h : common e xs zs r minorFile core)
    (o : Observation) (k : Nat) (hk : k ≤ s.disputed.length) :
    realized s e xs zs r core o k := by
  have a := exactChoice o.file s o.time k hk
  exact ⟨a.1,a.2,h.2.2 _ (totalChoice _) (orderChoice r _)⟩

def joint := ∃ core, common e xs zs r minorFile core ∧
  ∃ k ≤ s.disputed.length, (∀ i, fits s (obs i) k) ∧ ∀ o, realized s e xs zs r core o k

theorem joint105 (start : View minorFile) :
    joint s obs e xs zs r ↔ background e xs zs ∧ pairwise s obs := by
  constructor
  · rintro ⟨core,h,k,hk,f,_⟩
    exact ⟨(core105 e xs zs r start).mp ⟨core,h⟩,(pairTest s obs).mp ⟨k,hk,f⟩⟩
  rintro ⟨bg,ok⟩
  obtain ⟨core,h⟩ := (core105 e xs zs r start).mpr bg
  obtain ⟨k,hk,f⟩ := (pairTest s obs).mpr ok
  exact ⟨core,h,k,hk,f,fun o => realizedAt s e xs zs r core h o k hk⟩

def scan (os : List Observation) : Nat → Bool
  | 0 => os.all fun o => decide (o.lower ≤ value o.file s 0 ∧ value o.file s 0 ≤ o.upper)
  | k+1 => (os.all fun o => decide (o.lower ≤ value o.file s (k+1) ∧ value o.file s (k+1) ≤ o.upper)) ||
      scan os k

theorem scan_exact (os : List Observation) (n : Nat) :
    scan s os n = true ↔ ∃ k ≤ n, ∀ o ∈ os, fits s o k := by
  induction n with
  | zero => simp [scan,List.all_eq_true,fits]
  | succ n ih =>
    rw [scan,Bool.or_eq_true,ih,List.all_eq_true]
    simp only [decide_eq_true_eq]
    constructor
    · rintro (h|⟨k,h,f⟩)
      · exact ⟨_,Nat.le_refl _,h⟩
      exact ⟨k,by omega,f⟩
    rintro ⟨k,h,f⟩
    by_cases same : k = n+1
    · subst k; exact .inl f
    exact .inr ⟨k,by omega,f⟩

theorem scan105 (start : View minorFile) (bg : background e xs zs) (os : List Observation) :
    joint s (fun i : {o // o ∈ os} => i.val) e xs zs r ↔ scan s os s.disputed.length = true := by
  rw [joint105 _ _ _ _ _ _ start,←pairTest,scan_exact]
  constructor
  · rintro ⟨_,k,h,f⟩
    exact ⟨k,h,fun o m => f ⟨o,m⟩⟩
  rintro ⟨k,h,f⟩
  exact ⟨bg,k,h,fun i => f _ i.property⟩

open BookFilingIntersection (record a)
def y : Surety.Deadline.Band := ⟨1800,1900⟩
def left : HistoryAtCut := ⟨[],[a,y],by
  intro b m; simp at m; rcases m with rfl|rfl <;> unfold BookFilingUnits.valid <;> decide⟩
def right : HistoryAtCut := ⟨[],[y,a],by
  intro b m; simp at m; rcases m with rfl|rfl <;> unfold BookFilingUnits.valid <;> decide⟩
def rows : List Observation := [⟨record early [],by decide,100,100⟩,⟨record late [],by decide,0,0⟩]

theorem orderMatters :
    scan left rows 2 = true ∧ scan right rows 2 = false ∧
    scan right (rows.take 1) 2 = true ∧ scan right (rows.drop 1) 2 = true := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem hole : agrees (view (record early []) left) 50 ∧
    ¬ ∃ k ≤ left.disputed.length, value (record early []) left k = 50 := by
  apply (missed _ _ (by decide) _).mpr
  exact ⟨0,by decide,by decide,by decide⟩

end Obligations.Audit.BookCutJoint
