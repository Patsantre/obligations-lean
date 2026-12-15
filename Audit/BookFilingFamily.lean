import Audit.BookFilingIdentity
namespace Obligations.Audit.BookFilingFamily
open BookFilingIdentity BookAfterCut BookAcrossPayments
open BookSameData (Facts Choice Expenses Result View)
open BookShareHistory (Row Schedule bank)
open BookBeneficiary (Point)
open BookAcrossWitness (noneRequired)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

structure Core where
  schedule : Schedule
  guarantor : Nat
  principal : Nat

variable {z : Facts} (e : Expenses) (xs : List Row) (zs : List Point) (r : Policy)
def common (z : Facts) (k : Core) :=
  (∀ x ∈ xs ++ BookShareHistory.entries zs, BookShareHistory.bounded 450 x) ∧
  sharedEvery z (bank k.schedule) e k.guarantor k.principal ∧
  ∀ g, total g → follows r g →
    outcome z e xs zs r noneRequired ⟨k.schedule,g,k.guarantor,k.principal⟩

theorem core105 (start : View z) : (∃ k, common e xs zs r z k) ↔ background e xs zs := by
  have free : ∀ x n, noneRequired x n → usable x := fun _ _ h => False.elim h
  have iff := joint105 z e xs zs r start noneRequired free
  constructor
  · rintro ⟨k,b,_,all⟩
    exact (iff.mp ⟨b,_,all _ (totalChoice 0) (orderChoice r 0)⟩).1
  intro bg
  have co : coherent r noneRequired :=
    ⟨fun _ _ h => False.elim h,fun _ _ _ _ h => False.elim h⟩
  obtain ⟨bounds,⟨s,f,u,v⟩,_,_,_,⟨a,w,k,_,full⟩,_⟩ := iff.mpr ⟨bg,co⟩
  have same := moveAll z (bank s) e u v f start full
  refine ⟨⟨s,u,v⟩,bounds,same,?_⟩
  intro g t ord
  have req := BookAfterCutCase.prior z g t
  have changed (d : View z) : BookSameData.full d e (bank s) u v g := by
    obtain ⟨range,_,fees⟩ := (BookSameData.full_iff ..).mp (full d)
    exact (BookSameData.full_iff ..).mpr
      ⟨range,⟨req.1 d,fun x n y m => req.2 d x n d y m⟩,fees⟩
  obtain ⟨data,picks,all⟩ := same
  exact ⟨t,ord,fun _ _ no => False.elim no,⟨a,w,k,fun _ _ _ h => h,changed⟩,data,picks,all g t⟩

variable (scope : File z → Prop)
def coarse := ∃ k, common e xs zs r z k ∧ ∃ g, flat r scope g
def fine := ∃ k, common e xs zs r z k ∧ ∃ g, respond r scope g

theorem coarse105 (start : View z) :
    coarse e xs zs r scope ↔ background e xs zs ∧ comparable r scope := by
  rw [←core105 e xs zs r start,←compress]
  exact ⟨fun ⟨k,h,g⟩ => ⟨⟨k,h⟩,g⟩,fun ⟨⟨k,h⟩,g⟩ => ⟨k,h,g⟩⟩

theorem fine105 (start : View z) :
    fine e xs zs r scope ↔ background e xs zs ∧ ∀ c, scope c → consistent c := by
  rw [←core105 e xs zs r start,←refined r]
  exact ⟨fun ⟨k,h,g⟩ => ⟨⟨k,h⟩,g⟩,fun ⟨⟨k,h⟩,g⟩ => ⟨k,h,g⟩⟩

theorem answer105 (start : View z) (c : File z) (h : scope c) (n : Nat) :
    (∃ k, common e xs zs r z k ∧ ∃ g, respond r scope g ∧ g c (short c) = n) ↔
    fine e xs zs r scope ∧ bottom c ≤ n ∧ n ≤ top c := by
  constructor
  · rintro ⟨k,b,g,u,rfl⟩
    exact ⟨⟨k,b,g,u⟩,(range c _).mp (u.2.1 c h)⟩
  rintro ⟨ok,lo,hi⟩
  have all := ((fine105 e xs zs r scope start).mp ok).2
  obtain ⟨k,b,_⟩ := ok
  exact ⟨k,b,guide n,guides r scope all n,pinned c n ((range c n).mpr ⟨lo,hi⟩)⟩

def direct (c : File z) :=
  (∀ x ∈ c.filings, BookBands.direct x) ∧ (∀ x ∈ c.filings, localCheck c x)

theorem direct105 (start : View z) (bg : background e xs zs) :
    fine e xs zs r (direct (z := z)) := by
  apply (fine105 e xs zs r _ start).mpr
  exact ⟨bg,fun c h => nonempty c (allRows c h.1 h.2)⟩

open Consistency
abbrev Answer (z : Facts) := Core × (File z → Choice)
def model (start : View z) : Model (File z → Prop) Unit (File z) (File z) (Nat × Nat) (Answer z) where
  admissible b := b.cut = BookFill.ChargeTests.endDate ∧
    b.knownThrough.before BookBankGap.actual.known = false ∧ start.day ≤ b.knownThrough.day ∧
    (∀ c, b.history c → c.t.day ≤ b.knownThrough.day ∧ direct c) ∧ background e xs zs
  possible b o := common e xs zs r z o.1 ∧ (∀ c, total (o.2 c) ∧ follows r (o.2 c)) ∧
    ∀ c d, b.history c → b.history d → bottom c = bottom d → top c = top d →
      o.2 c = o.2 d ∧ o.2 c (short c) = o.2 d (short d)
  derives b c d t := b.history c ∧ d = c ∧ t = (firm c,potential c)
  satisfies o c t := t.1 ≤ o.2 c (short c) ∧ o.2 c (short c) ≤ t.2
  gap b c := b.history c ∧ firm c < potential c

theorem all105 (start : View z) : JointlyRealizable (model e xs zs r start) := by
  rintro b ⟨_,_,_,h,bg⟩
  obtain ⟨k,base,g,t,ok,same⟩ := direct105 e xs zs r start bg
  refine ⟨(k,g),⟨base,t,fun c d hc hd => same c d (h c hc).2 (h d hd).2⟩,?_⟩
  rintro c _ _ ⟨hc,rfl,rfl⟩
  exact (ok _ (h _ hc).2).2

local notation "M" => model e xs zs r
abbrev Case (z : Facts) := Assessment (File z → Prop) Unit
def witness (start : View z) (b : Case z) (o : Answer z) :=
  (M start).possible b o ∧ ∀ c d t, (M start).derives b c d t → (M start).satisfies o d t

theorem interval105 (start : View z) (b : Case z) (ok : (M start).admissible b)
    (c : File z) (hc : b.history c) (n : Nat) :
    (∃ o, witness e xs zs r start b o ∧ o.2 c (short c) = n) ↔
    firm c ≤ n ∧ n ≤ potential c := by
  obtain ⟨_,_,_,h,bg⟩ := ok
  constructor
  · rintro ⟨o,⟨_,ans⟩,rfl⟩
    exact ans c c _ ⟨hc,rfl,rfl⟩
  intro bounds
  have k := (h c hc).2
  have limits : bottom c ≤ n ∧ n ≤ top c := by
    have eq := full c (allRows c k.1 k.2)
    rw [eq.1,eq.2]
    exact bounds
  obtain ⟨core,shared,g,⟨t,u,same⟩,eq⟩ :=
    (answer105 e xs zs r direct start c k n).mpr ⟨direct105 e xs zs r start bg,limits⟩
  refine ⟨(core,g),⟨⟨shared,t,fun x y a v => same x y (h x a).2 (h y v).2⟩,?_⟩,eq⟩
  rintro x _ _ ⟨v,rfl,rfl⟩
  exact (u _ (h _ v).2).2

theorem gap105 (start : View z) (b : Case z) (ok : (M start).admissible b)
    (c : File z) (hc : b.history c) :
    (M start).gap b c ↔ ∃ o u, witness e xs zs r start b o ∧ witness e xs zs r start b u ∧
      o.2 c (short c) < u.2 c (short c) := by
  have test := interval105 e xs zs r start b ok c hc
  constructor
  · rintro ⟨_,lt⟩
    obtain ⟨o,h,l⟩ := (test _).mpr ⟨Nat.le_refl _,Nat.le_of_lt lt⟩
    obtain ⟨u,g,k⟩ := (test _).mpr ⟨Nat.le_of_lt lt,Nat.le_refl _⟩
    exact ⟨o,u,h,g,by rw [l,k];exact lt⟩
  rintro ⟨o,u,h,g,lt⟩
  exact ⟨hc,Nat.lt_of_le_of_lt ((test _).mp ⟨o,h,rfl⟩).1
    (Nat.lt_of_lt_of_le lt ((test _).mp ⟨u,g,rfl⟩).2)⟩

end Obligations.Audit.BookFilingFamily
