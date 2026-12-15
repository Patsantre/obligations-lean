import Audit.BookEditions
namespace Obligations.Audit.BookEditionsCase
open BookEditions
open BookAfterCut BookAfterCutOrder
open BookJointChoice (bind_mem)
open BookSameData (Facts Choice Expenses)
open BookAuthorArchive (Journal)
open Surety (Filing)
open SuretyConsistency (FilingBounds)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000


open BookAfterCutCase (solved result)
open BookShareHistory (Row)
open BookBeneficiary (Point)
variable {z : Facts} {ps : History}

abbrev Request (z : Facts) (ps : History) := Day z ps → List Document → Nat → Prop
abbrev Batch (z : Facts) (ps : History) := List (Day z ps × List Document × Nat)
abbrev Rule := Nat → List Document → List (List Revision)
def extremes (d : Nat) (xs : List Document) := [extreme d false xs,extreme d true xs]
def useRule : Policy → Rule
  | .common => alternatives
  | .ordered => extremes

def expand (rule : Rule) (ts : Batch z ps) : BookAfterCut.Batch z ps :=
  ts.bind fun t => (rule t.1.day t.2.1).map fun vs => (t.1,journal t.1.day vs,t.2.2)

def requested (ts : Batch z ps) : Request z ps := fun t xs n => (t,xs,n) ∈ ts
def inputs (rule : Rule) (q : Request z ps) : Wants z ps :=
  fun t ys n => ∃ xs, q t xs n ∧ ∃ vs ∈ rule t.day xs, journal t.day vs = ys

theorem compile (rule : Rule) (ts : Batch z ps) :
    BookAfterCut.asks (expand rule ts) = inputs rule (requested ts) := by
  funext t ys n
  apply propext
  constructor
  · intro mem
    obtain ⟨⟨d,xs,k⟩,h,m⟩ := bind_mem.mp mem
    obtain ⟨vs,a,e⟩ := List.mem_map.mp m
    change (d,journal d.day vs,k) = (t,ys,n) at e
    cases e
    exact ⟨xs,h,vs,a,rfl⟩
  rintro ⟨xs,h,vs,m,rfl⟩
  exact bind_mem.mpr ⟨(t,xs,n),h,List.mem_map.mpr ⟨vs,m,rfl⟩⟩

theorem agrees (r : Policy) (q : Request z ps) (f : Choice) (ord : follows r f) :
    realizes (inputs (useRule r) q) f ↔ realizes (inputs alternatives q) f := by
  cases r with
  | common => exact Iff.rfl
  | ordered =>
    constructor
    · rintro h t _ n ⟨xs,hit,vs,mem,rfl⟩
      have both (b : Bool) : f (endpoint t xs b) = n := by
        apply h t (journal t.day (extreme t.day b xs)) n
        refine ⟨xs,hit,_,?_,rfl⟩
        cases b <;> simp [useRule,extremes]
      have w := sandwich t xs vs mem
      have l : f (endpoint t xs false) ≤ f (reading t vs) :=
        ord _ _ (reachable t _) (reachable t _) w.1
      have u : f (reading t vs) ≤ f (endpoint t xs true) :=
        ord _ _ (reachable t _) (reachable t _) w.2
      rw [both] at l u
      exact Nat.le_antisymm u l
    rintro h t _ n ⟨xs,hit,vs,mem,rfl⟩
    apply h t _ n
    refine ⟨xs,hit,vs,?_,rfl⟩
    simp [useRule,extremes] at mem
    rcases mem with rfl|rfl <;> exact member ..

variable (e : Expenses) (xs : List Row) (zs : List Point) (r : Policy)
def robust (q : Request z ps) :=
  solved z ps e xs zs r (inputs alternatives q)

theorem reduced (q : Request z ps) :
    solved z ps e xs zs r (inputs (useRule r) q) ↔ robust e xs zs r q := by
  unfold robust solved
  refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun s => exists_congr fun f =>
    exists_congr fun u => exists_congr fun v => ?_))
  constructor
  · rintro ⟨a,b,c,h⟩
    exact ⟨a,b,(agrees r q f b).mp c,h⟩
  rintro ⟨a,b,c,h⟩
  exact ⟨a,b,(agrees r q f b).mpr c,h⟩

def decision (ts : Batch z ps) :=
  BookAfterCutCase.decision z ps e xs zs r (expand (useRule r) ts)

theorem decision105 (start : BookSameData.View z) (ts : Batch z ps) :
    decision e xs zs r ts = true ↔ robust e xs zs r (requested ts) := by
  rw [decision,BookAfterCutCase.decision105 _ _ _ _ _ _ start,compile,reduced]


def background (ps : History) :=
  fresh ps ∧ (∀ p ∈ zs, p.reimbursed ≤ 420) ∧
    BookShareHistory.check 450 (xs ++ BookShareHistory.entries zs) = true ∧ BookSameData.determined e

theorem joint105 (start : BookSameData.View z) (q : Request z ps) :
    robust e xs zs r q ↔ background e xs zs ps ∧ coherent r (project (inputs alternatives q)) := by
  constructor
  · rintro ⟨fr,b,w⟩
    have prev : ∀ p ∈ zs, p.reimbursed ≤ 420 := by
      obtain ⟨s,f,u,v,_,_,_,h,_⟩ := w
      exact h.2.2.1.2.1
    obtain ⟨h,c,k⟩ := (BookAfterCutCase.joint105 _ _ _ _ _ _ start _ prev b).mp w
    exact ⟨⟨fr,prev,h,k⟩,c⟩
  rintro ⟨⟨fr,prev,h,k⟩,c⟩
  have b := ((BookShareHistory.exact105 _).mp h).1
  exact ⟨fr,b,(BookAfterCutCase.joint105 _ _ _ _ _ _ start _ prev b).mpr ⟨h,c,k⟩⟩

def one (t : Day z ps) (docs : List Document) (n : Nat) : Request z ps :=
  fun u ds m => u = t ∧ ds = docs ∧ m = n

theorem single (t : Day z ps) (docs : List Document) (n : Nat) :
    coherent r (project (inputs alternatives (one t docs n))) ↔
    lo (endpoint t docs true) ≤ n ∧ n ≤ hi (endpoint t docs false) := by
  constructor
  · intro h
    have both (b : Bool) : BookEffective.legal (endpoint t docs b) n :=
      h.1 _ n ⟨t,journal t.day (extreme t.day b docs),
        ⟨docs,⟨rfl,rfl,rfl⟩,_,member _ _ _,rfl⟩,rfl⟩
    exact ⟨(both true).1,(both false).2⟩
  rintro ⟨l,u⟩
  constructor
  · rintro _ m ⟨d,ys,⟨ds,⟨rfl,rfl,rfl⟩,vs,mem,rfl⟩,rfl⟩
    have w := sandwich d ds vs mem
    exact ⟨Nat.le_trans (ends _ _ _ w.2).1 l,Nat.le_trans u (ends _ _ _ w.1).2⟩
  rintro _ i _ j ⟨_,_,⟨_,⟨_,_,a⟩,_⟩,_⟩ ⟨_,_,⟨_,⟨_,_,b⟩,_⟩,_⟩ _
  exact Nat.le_of_eq (a.trans b.symm)

theorem interval105 (start : BookSameData.View z) (t : Day z ps) (docs : List Document) (n : Nat) :
    robust e xs zs r (one t docs n) ↔ background e xs zs ps ∧
      lo (endpoint t docs true) ≤ n ∧ n ≤ hi (endpoint t docs false) := by
  rw [joint105 _ _ _ _ start,single]

theorem gap105 (start : BookSameData.View z) (t : Day z ps) (docs : List Document) :
    (∃ n m, robust e xs zs r (one t docs n) ∧ robust e xs zs r (one t docs m) ∧ n ≠ m) ↔
    background e xs zs ps ∧ lo (endpoint t docs true) < hi (endpoint t docs false) := by
  simp only [interval105 _ _ _ _ start]
  constructor
  · rintro ⟨n,m,⟨h,a,b⟩,⟨_,c,d⟩,ne⟩
    exact ⟨h,by omega⟩
  rintro ⟨h,l⟩
  exact ⟨_,_,⟨h,Nat.le_refl _,Nat.le_of_lt l⟩,⟨h,Nat.le_of_lt l,Nat.le_refl _⟩,Nat.ne_of_lt l⟩


open Consistency
def model (start : BookSameData.View z) :
    Model (Request z ps) Unit (Day z ps × List Document × List Revision) FilingBounds Nat BookSameData.Result where
  admissible a := a.cut = BookFill.ChargeTests.endDate ∧
    a.knownThrough.before BookBankGap.actual.known = false ∧ start.day ≤ a.knownThrough.day ∧
    (∀ t docs n, a.history t docs n → t.day ≤ a.knownThrough.day) ∧
    background e xs zs ps ∧ coherent r (project (inputs alternatives a.history))
  possible _ o := result z ps e xs zs r (fun _ _ _ => False) o.share o.choose o.guarantor o.principal
  derives a t k n := a.history t.1 t.2.1 n ∧ t.2.2 ∈ alternatives t.1.day t.2.1 ∧ k = reading t.1 t.2.2
  satisfies o k n := o.choose k = n
  gap a k := ∃ t : Day z ps, ∃ docs vs, t.day ≤ a.knownThrough.day ∧ vs ∈ alternatives t.day docs ∧
    reading (z := z) (ps := ps) t vs = k ∧
    ∃ s f l m s' f' l' m',
      result z ps e xs zs r (inputs alternatives a.history) s f l m ∧
      result z ps e xs zs r (inputs alternatives a.history) s' f' l' m' ∧ f k ≠ f' k

theorem all105 (start : BookSameData.View z) :
    JointlyRealizable (model (ps := ps) e xs zs r start) := by
  rintro a ⟨_,_,_,_,ok,h⟩
  obtain ⟨_,_,s,f,l,m,v,w,keep,rest⟩ := (joint105 _ _ _ _ start a.history).mpr ⟨ok,h⟩
  refine ⟨⟨s,f,l,m⟩,⟨v,w,fun _ _ _ no => False.elim no,rest⟩,?_⟩
  rintro ⟨t,docs,vs⟩ _ n ⟨hit,mem,rfl⟩
  exact keep t _ n ⟨docs,hit,vs,mem,rfl⟩

end Obligations.Audit.BookEditionsCase
