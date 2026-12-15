import Audit.BookManyExamples
namespace Obligations.Audit.BookManyModel
open BookAcrossPayments BookManyPayments BookAfterCut Consistency
open BookSameData (Facts Expenses Result)
open PaymentComponents (Debt)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {I : Type} {z : Facts} {d : Debt}
variable (r : Policy) (p : Prior z d) (a : I → Request z d)
  (e : Expenses) (rows : List BookShareHistory.Row) (points : List BookBeneficiary.Point)


abbrev Answer (I : Type) := (I → Nat) × Result

def spec (q : Request z d) (i : I) (o : Answer I) :=
  (q.low ≤ o.1 i ∧ o.1 i ≤ q.high) ∧
  ∀ x, current q.versions x → o.2.choose x = o.1 i

def model (start : BookSameData.View z) : Model (I → Request z d) Unit I I (Request z d) (Answer I) where
  admissible b := b.cut = BookFill.ChargeTests.endDate ∧
    b.knownThrough.before BookBankGap.actual.known = false ∧ start.day ≤ b.knownThrough.day ∧
    (∀ v n, p v n → v.t.day ≤ b.knownThrough.day) ∧
    (∀ i v, (b.history i).versions v → v.t.day ≤ b.knownThrough.day) ∧
    BookNetReceipts.linked d z ∧ background e rows points
  possible _ o := (∀ x ∈ rows ++ BookShareHistory.entries points, BookShareHistory.bounded 450 x) ∧
    outcome z e rows points r (priorKeys p) o.2
  derives b i j q := i = j ∧ q = b.history i
  satisfies o j q := spec q j o
  gap b i := safe r p b.history ∧ coherent r (priorKeys p) ∧
    ∃ n m, allowed r p b.history i n ∧ allowed r p b.history i m ∧ n < m

local notation "M" => model (I := I) r p e rows points
local notation "Case" => Assessment (I → Request z d) Unit

def witness (start : BookSameData.View z) (b : Case) (o : Answer I) :=
  (M start).possible b o ∧ ∀ i j q, (M start).derives b i j q → (M start).satisfies o j q

theorem exact105 (start : BookSameData.View z) (b : Case) (valid : (M start).admissible b) (f : I → Nat) :
    (∃ o, witness r p e rows points start b (f,o)) ↔ solves r p b.history e rows points f := by
  obtain ⟨_,_,_,_,_,link,_⟩ := valid
  constructor
  · rintro ⟨o,⟨bounds,t,h,old,w⟩,each⟩
    have same (i : I) : spec (b.history i) i (f,o) := each i i _ ⟨rfl,rfl⟩
    refine ⟨link,fun i => (same i).1,fun v day => BookNetReceipts.posted _ _ day z v.ordered,
      bounds,o,t,h,?_,w⟩
    rintro x n (k|⟨i,k,rfl⟩)
    · exact old x n k
    exact (same i).2 x k
  rintro ⟨_,ranges,_,bounds,o,t,h,all,w⟩
  refine ⟨o,⟨bounds,t,h,fun x n k => all x n (.inl k),w⟩,?_⟩
  rintro i _ _ ⟨rfl,rfl⟩
  exact ⟨ranges i,fun x k => all x _ (.inr ⟨i,k,rfl⟩)⟩

theorem criterion (start : BookSameData.View z) (b : Case) (valid : (M start).admissible b) :
    (∃ o, witness r p e rows points start b o) ↔ coherent r (priorKeys p) ∧ safe r p b.history := by
  have link := valid.2.2.2.2.2.1
  have bg := valid.2.2.2.2.2.2
  have h := many105 r p b.history e rows points start
  rw [base,and_iff_right link,and_iff_right bg] at h
  rw [←h]
  constructor
  · rintro ⟨⟨f,o⟩,k⟩
    exact ⟨f,(exact105 _ _ _ _ _ _ b valid f).mp ⟨o,k⟩⟩
  rintro ⟨f,k⟩
  obtain ⟨o,ok⟩ := (exact105 _ _ _ _ _ _ b valid f).mpr k
  exact ⟨(f,o),ok⟩

theorem gap105 (start : BookSameData.View z) (b : Case) (valid : (M start).admissible b) (i : I) :
    (M start).gap b i ↔ ∃ o u, witness r p e rows points start b o ∧
      witness r p e rows points start b u ∧ o.1 i < u.1 i := by
  have validAt (n : Nat) := BookManyPayments.interval105 r p b.history e rows points start i n
  constructor
  · rintro ⟨s,c,n,m,l,u,lt⟩
    have bg : base r p e rows points := ⟨valid.2.2.2.2.2.1,valid.2.2.2.2.2.2,c⟩
    obtain ⟨f,h,rfl⟩ := (validAt n).mpr ⟨bg,s,l⟩
    obtain ⟨g,k,rfl⟩ := (validAt m).mpr ⟨bg,s,u⟩
    obtain ⟨o,t⟩ := (exact105 _ _ _ _ _ _ b valid f).mpr h
    obtain ⟨v,w⟩ := (exact105 _ _ _ _ _ _ b valid g).mpr k
    exact ⟨(f,o),(g,v),t,w,lt⟩
  rintro ⟨⟨f,o⟩,⟨g,v⟩,t,w,lt⟩
  have h := (exact105 _ _ _ _ _ _ b valid f).mp ⟨o,t⟩
  have k := (exact105 _ _ _ _ _ _ b valid g).mp ⟨v,w⟩
  obtain ⟨bg,s,l⟩ := (validAt _).mp ⟨f,h,rfl⟩
  exact ⟨s,bg.2.2,_,_,l,((validAt _).mp ⟨g,k,rfl⟩).2.2,lt⟩

def withinScope (start : BookSameData.View z) (scope : Case → Prop) :=
  { M start with admissible := fun b => (M start).admissible b ∧ scope b }

theorem all105 (start : BookSameData.View z) (scope : Case → Prop) :
    JointlyRealizable (withinScope r p e rows points start scope) ↔
    ∀ b, (M start).admissible b → scope b → coherent r (priorKeys p) ∧ safe r p b.history := by
  constructor
  · exact fun h b valid mem => (criterion _ _ _ _ _ start b valid).mp (h b ⟨valid,mem⟩)
  rintro h b ⟨valid,mem⟩
  exact (criterion _ _ _ _ _ start b valid).mpr (h b valid mem)

open BookManyExamples (Slot restricted omit minimal)
open BookManySolver (requests)
open BookSameData (minorFile bill firstDay)
open BookNetReceipts (opening)
open BookEditionsTests (points)
abbrev File := Assessment (Slot → Request minorFile opening) Unit
def four : File :=
  ⟨requests restricted,BookFill.ChargeTests.endDate,BookBankGap.actual.known,()⟩
def trial := model (I := Slot) (d := opening) .common (fixed []) bill [] BookEditionsTests.points firstDay
def onlyFour := withinScope .common (fixed []) bill [] BookEditionsTests.points firstDay (fun b => b = four)

theorem live : trial.admissible four := by
  refine ⟨rfl,by decide,by decide,?_,?_,rfl,BookAcrossPayments.bg⟩
  · intro v n h
    cases h
  intro i v h
  change v ∈ (restricted i).versions at h
  cases i <;> simp [restricted,BookManyExamples.bridge] at h
  all_goals first | subst v; decide | rcases h with rfl|rfl <;> decide

theorem anyThree (skip : Slot) :
    ∃ o, trial.possible four o ∧ ∀ i, i ≠ skip → spec (four.history i) i o := by
  obtain ⟨f,_,bounds,_,b,o,t,h,k,w⟩ := minimal.2 skip
  refine ⟨(f,o),⟨b,t,h,fun x n m => k x n (.inl m),w⟩,?_⟩
  intro i ne
  have eq : requests (omit skip) i = four.history i := by
    change requests (omit skip) i = requests restricted i
    unfold BookManySolver.requests
    rw [omit,if_neg (Ne.symm ne)]
  rw [←eq]
  exact ⟨bounds i,fun x m => k x _ (.inr ⟨i,m,rfl⟩)⟩

theorem apart : Compatible onlyFour ∧ ¬ JointlyRealizable onlyFour := by
  constructor
  · rintro b ⟨_,rfl⟩ i j k q s ⟨eq1,eq2⟩ ⟨eq3,eq4⟩
    subst q s i j
    have other (x : Slot) : ∃ y : Slot, x ≠ y := by
      cases x
      · exact ⟨.one,by decide⟩
      all_goals exact ⟨.left,by decide⟩
    obtain ⟨y,ne⟩ := other k
    obtain ⟨o,b,specs⟩ := anyThree y
    exact ⟨o,b,specs _ ne,specs _ ne⟩
  intro all
  obtain ⟨⟨f,o⟩,w⟩ := all four ⟨live,rfl⟩
  exact minimal.1 ⟨f,(exact105 _ _ _ _ _ firstDay four live f).mp ⟨o,w⟩⟩

end Obligations.Audit.BookManyModel
