import Audit.BookShareHistory
namespace Obligations.Audit.BookSameData
open BookFill BookFill.ChargeTests BookChronology BookAuthorArchive BookSanctionTests
open Surety BookReadings Consistency
open PersonalLiquidationConsistency (Sequence)
open SuretyConsistency (FilingBounds)
open BookShareHistory (Schedule Row bank entries)
open BookAnnex (Ground Cause cost)
open IndependentGuarantee.BeneficiaryLiability (Finding)
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

structure Facts where
  part : Bool
  objected : Bool
  intact : Bool
  yes : Bool
  seq : Sequence
  other : Nat
  cash : Nat
  sale : Distribution
  acct : Collection String String sale
  resale : ResaleOK limited sale provedIV 5 endDate
  title : TitleOK limited sale provedIV endDate enteredIV acct
  doc : sameDocument limited sale provedIV endDate enteredIV

def minorFile : Facts :=
  ⟨true,true,true,true,.deathFirst,100,300,partialSale,accountMinor,resaleMinor,registeredMinor,rfl⟩
def majorFile : Facts :=
  ⟨false,false,false,false,.liquidationFirst,200,700,majorSale,accountMajor,resaleMajor,registeredMajor,rfl⟩

def ledger (z : Facts) := receive cappedOut 5 z.sale
def closing (z : Facts) := BookFill.ChargeTests.finish z.part z.objected z.intact z.yes z.seq

theorem different :
    (ledger minorFile).file.loan.payments ≠ (ledger majorFile).file.loan.payments ∧
    (closing minorFile).sequence ≠ (closing majorFile).sequence := by
  constructor
  · intro h
    have e := congrArg (fun xs => xs.head?.map (·.amount)) h
    change some 300 = some 700 at e
    contradiction
  intro h
  change Sequence.deathFirst = Sequence.liquidationFirst at h
  contradiction

def ready (z : Facts) (day amount : Nat) :=
  Realized limited (ctx policy) ⟨none,.prohibited⟩ cappedOut endDate day amount both z.cash 5 z.sale

theorem unique (z : Facts) (day a b : Nat) (h : ready z day a) (k : ready z day b) : a = b := by
  have t := h.dueNow.symm.trans k.dueNow
  exact Except.ok.inj t


structure View (z : Facts) where
  day : Nat
  amount : Nat
  ok : ready z day amount

variable {z : Facts}
def sig (v : View z) (xs : Journal) :=
  (docket (ledger z) endDate v.day v.amount xs).history

abbrev Choice := FilingBounds → Nat
abbrev Requests (z : Facts) := View z → Journal → Nat → Prop
def fixes (f : Choice) (v : View z) (xs : Journal) (n : Nat) := f (sig v xs) = n

def respects (q : Requests z) (f : Choice) :=
  ∀ v xs n, q v xs n → fixes f v xs n

def constraints (q : Requests z) :=
  (∀ v xs n, q v xs n → BookEffective.legal (sig v xs) n) ∧
  ∀ v xs n w ys m, q v xs n → q w ys m → sig v xs = sig w ys → n = m

def permitted (v : View z) (f : Choice) :=
  demands (ledger z) endDate v.day v.amount (fixes f v)

theorem select (q : Requests z) :
    constraints q ↔ ∃ f, respects q f ∧ ∀ v : View z, permitted v f := by
  constructor
  · rintro ⟨legal,same⟩
    let ask := fun d => ∃ n, ∃ v xs, q v xs n ∧ sig v xs = d
    letI decAsk : ∀ d, Decidable (ask d) := fun _ => Classical.propDecidable _
    let f : Choice := fun d => if e : ask d then e.choose else min d.collectible d.lower
    refine ⟨f,?_,?_⟩
    · intro v xs n h
      have e : ask (sig v xs) := ⟨n,v,xs,h,rfl⟩
      unfold fixes
      dsimp only [f]
      rw [dif_pos e]
      obtain ⟨w,ys,t,eq⟩ := e.choose_spec
      exact same w ys _ v xs n t h eq
    intro v
    constructor
    · rintro xs n rfl
      change BookEffective.legal (sig v xs) (f (sig v xs))
      dsimp only [f]
      split
      · next e =>
        obtain ⟨w,ys,t,eq⟩ := e.choose_spec
        have ok := legal w ys _ t
        rw [eq] at ok
        exact ok
      exact (BookChronology.range endDate v.day v.amount _ _).mp
        (endpoints endDate v.day v.amount _ (summary_ok (ledger z) endDate v.day xs).2).1
    intro xs n ys m h k eq
    exact h.symm.trans ((congrArg f eq).trans k)
  rintro ⟨f,keep,all⟩
  refine ⟨fun v xs n hx => (all v).1 xs n (keep v xs n hx),?_⟩
  intro v xs n w ys m h k eq
  exact (keep v xs n h).symm.trans ((congrArg f eq).trans (keep w ys m k))

def firstDay : View minorFile := ⟨8,500,minor⟩
def nextDay : View minorFile := ⟨9,500,
  ⟨rfl,by decide,by decide,by decide,rfl,rfl,rfl,rfl⟩⟩
def largeFirst : View majorFile := ⟨8,300,major⟩
def largeNext : View majorFile := ⟨9,300,laterSale⟩


open Security
def receipts (v : View z) :=
  let f := (ledger z).file
  totalBy (postedInstallments f.loan f.journal).payments v.day

theorem stable (v w : View z) (a : v.amount = w.amount) (b : receipts v = receipts w) (xs : Journal) :
    sig v xs = sig w xs := by
  have eq : BookChronology.step (ledger z).file endDate v.day =
      BookChronology.step (ledger z).file endDate w.day := by
    funext x s
    unfold receipts at b
    dsimp only at b
    unfold BookChronology.step
    dsimp only
    rw [b]
  change FilingBounds.mk v.amount (summaryOf (ledger z) endDate v.day xs).2.1
    (summaryOf (ledger z) endDate v.day xs).2.2 (summaryOf (ledger z) endDate v.day xs).1 = _
  have same : summaryOf (ledger z) endDate v.day xs = summaryOf (ledger z) endDate w.day xs := by
    unfold summaryOf scan
    rw [eq]
  rw [same,a]
  rfl

theorem bothDays (xs : Journal) :
    sig firstDay xs = sig nextDay xs ∧ sig largeFirst xs = sig largeNext xs :=
  ⟨stable _ _ rfl rfl xs,stable _ _ rfl rfl xs⟩


structure Expenses where
  g : Ground
  a : Cause
  b : Cause
  x : Nat
  y : Nat
  reports : List Finding
  eq : BookFinding.equivalent [BookFinding.report (BookAnnex.grounds g)] reports

def settled (e : Expenses) (d : Int) (u v : Nat) :=
  ∃ i j, cost e.g e.x e.a = some i ∧ cost e.g e.y e.b = some j ∧
    u = d.toNat + i ∧ v = BookUnified.burden d + j

def full (t : View z) (e : Expenses) (d : Int) (u v : Nat) (f : Choice) :=
  BookDoubt.account .author z.part z.objected z.intact z.yes z.seq d z.other t.day t.amount
    z.cash z.sale z.acct 0 (fixes f t) e.g e.x e.y e.a e.b u v ∧
  BookDoubt.timeline ∧ BookDoubt.matchAt d e.g e.x e.y e.a e.b u v e.reports

theorem full_iff (t : View z) (e : Expenses) (d : Int) (u v : Nat) (f : Choice) :
    full t e d u v f ↔ (0 ≤ d ∧ d ≤ 30) ∧ permitted t f ∧ settled e d u v := by
  unfold full
  rw [BookDoubt.account_iff,BookDoubt.revised105 .author z.part z.objected z.intact z.yes z.seq
    d z.other t.day t.amount z.cash z.sale z.acct t.ok z.resale z.title z.doc,
    BookDoubt.match_iff _ _ _ _ _ _ _ _ _ e.eq]
  constructor
  · rintro ⟨⟨⟨b,_,req⟩,net⟩,_⟩
    exact ⟨b,req,(BookAnnex.balance_iff _ _ b ..).mp net⟩
  rintro ⟨b,req,h⟩
  have net := (BookAnnex.balance_iff e.g d b e.x e.y e.a e.b u v).mpr h
  exact ⟨⟨⟨b,rfl,req⟩,net⟩,⟨BookDoubt.copy.1,BookDoubt.messages.1,BookDoubt.sequence⟩,net⟩

open BookBeneficiary (Point)
def together (q : Requests z) (e : Expenses) (xs : List Row) (zs : List Point)
    (s : BookShareHistory.Schedule) (f : Choice) (u v : Nat) :=
  BookShareHistory.legal 450 s ∧ BookShareHistory.records (xs ++ entries zs) s ∧
  BookExpenseLink.history zs (bank s) ∧ respects q f ∧
  ∀ t : View z, full t e (bank s) u v f

def determined (e : Expenses) :=
  (∃ i, cost e.g e.x e.a = some i) ∧ (∃ j, cost e.g e.y e.b = some j)

theorem joint105 (q : Requests z) (e : Expenses) (xs : List Row) (zs : List Point)
    (start : View z) (prev : ∀ p ∈ zs, p.reimbursed ≤ 420)
    (bounds : ∀ x ∈ xs ++ entries zs, BookShareHistory.bounded 450 x) :
    (∃ s f u v, together q e xs zs s f u v) ↔
      BookShareHistory.check 450 (xs ++ entries zs) = true ∧ constraints q ∧ determined e := by
  constructor
  · rintro ⟨s,f,u,v,h,r,_,keep,all⟩
    have localOk := fun t => (full_iff ..).mp (all t)
    obtain ⟨i,j,a,b,_⟩ := (localOk start).2.2
    exact ⟨(BookShareHistory.check_iff ..).mpr (BookShareHistory.necessary _ _ bounds s h r),
      (select q).mpr ⟨f,keep,fun t => (localOk t).2.1⟩,⟨i,a⟩,⟨j,b⟩⟩
  rintro ⟨ok,qs,⟨i,l⟩,⟨j,r⟩⟩
  obtain ⟨s,h,w,_⟩ := ((BookShareHistory.exact105 _).mp ok).2
  obtain ⟨f,keep,all⟩ := (select q).mp qs
  have accepted := BookShareHistory.accepted s h zs prev (fun x hx =>
    w x (List.mem_append_of_mem_right _ hx))
  obtain ⟨bound,hist⟩ := (BookExpenseLink.accepted ..).mp accepted
  exact ⟨s,f,(bank s).toNat+i,BookUnified.burden (bank s)+j,h,w,hist,keep,
    fun t => (full_iff ..).mpr ⟨bound,all t,i,j,l,r,rfl,rfl⟩⟩


abbrev Batch (z : Facts) := List (View z × Journal × Nat)
def requested (ts : Batch z) : Requests z := fun t xs n => (t,xs,n) ∈ ts
def line (x : View z × Journal × Nat) := (sig x.1 x.2.1,x.2.2)
def test (ts : Batch z) := BookEffective.check (ts.map line)

theorem test_iff (ts : Batch z) : test ts = true ↔ constraints (requested ts) := by
  rw [test,BookEffective.check_iff]
  constructor
  · intro h
    have one (t xs n) (m : requested ts t xs n) :
        BookEffective.legal (sig t xs) n ∧ BookEffective.assign (ts.map line) (sig t xs) = n :=
      h (line (t,xs,n)) (List.mem_map_of_mem line m)
    refine ⟨fun t xs n m => (one t xs n m).1,?_⟩
    intro t xs n w ys k a b eq
    exact (one t xs n a).2.symm.trans ((congrArg _ eq).trans (one w ys k b).2)
  intro ok
  obtain ⟨f,keep,_⟩ := (select _).mp ok
  have fix : ∀ p ∈ ts.map line, f p.1 = p.2 := by
    intro p hp
    obtain ⟨⟨t,xs,n⟩,h,rfl⟩ := List.mem_map.mp hp
    exact keep t xs n h
  intro p hp
  refine ⟨?_,BookEffective.recover _ f fix p hp⟩
  obtain ⟨⟨t,xs,n⟩,h,rfl⟩ := List.mem_map.mp hp
  exact ok.1 t xs n h

def claim (day amount : Nat) (formal : Bool) : Journal :=
  [{suit with atTime := ⟨day,0⟩, principalClaimed := amount, route := if formal then .court else .informalDemand}]

def bill : Expenses := ⟨.both,.document,.demand,3,7,
  [BookFinding.report (BookAnnex.grounds .both)],by
    constructor <;> intro x h <;> exact ⟨x,h,rfl,BookFinding.reflexive _⟩⟩

def request (a b : Nat) : Batch minorFile :=
  [(firstDay,claim 7 700 true,a),(nextDay,claim 7 700 true,b)]

theorem sample (a b : Nat) :
    (∃ s f u v, together (requested (request a b)) bill [] [⟨410,25⟩,⟨420,35⟩] s f u v) ↔
    a ≤ 500 ∧ a = b := by
  rw [joint105 _ _ _ _ firstDay (by simp) (by simp [BookShareHistory.entries,BookShareHistory.bounded])]
  have charges : determined bill := ⟨⟨3,rfl⟩,⟨7,rfl⟩⟩
  have valid : BookShareHistory.check 450 ([] ++ BookShareHistory.entries [⟨410,25⟩,⟨420,35⟩]) = true := by decide
  rw [and_iff_right valid,and_iff_left charges,←test_iff,test,BookEffective.check_iff]
  let k := sig firstDay (claim 7 700 true)
  change (∀ t ∈ [(k,a),(k,b)], BookEffective.legal t.1 t.2 ∧
    BookEffective.assign [(k,a),(k,b)] t.1 = t.2) ↔ _
  have l (n : Nat) : BookEffective.legal k n ↔ n ≤ 500 := by
    change (0 ≤ n ∧ n ≤ 500) ↔ _
    omega
  simp [List.forall_mem_cons,l,BookEffective.assign]
  omega


def decision (ts : Batch z) (e : Expenses) (xs : List Row) (zs : List Point) :=
  BookShareHistory.check 450 (xs ++ BookShareHistory.entries zs) &&
  test ts && (cost e.g e.x e.a).isSome && (cost e.g e.y e.b).isSome &&
  zs.all (fun p => decide (p.reimbursed ≤ 420))

def feasible (q : Requests z) (e : Expenses) (xs : List Row) (zs : List Point) :=
  (∀ x ∈ xs ++ BookShareHistory.entries zs, BookShareHistory.bounded 450 x) ∧
    ∃ s f u v, together q e xs zs s f u v

theorem decision105 (start : View z) (ts : Batch z) (e : Expenses) (xs : List Row) (zs : List Point) :
    decision ts e xs zs = true ↔ feasible (requested ts) e xs zs := by
  have someCost (a : Option Nat) : a.isSome = true ↔ ∃ n, a = some n := by cases a <;> simp
  simp only [decision,Bool.and_eq_true,someCost,List.all_eq_true,decide_eq_true_iff,test_iff]
  constructor
  · rintro ⟨⟨⟨⟨ok,h⟩,l⟩,r⟩,prev⟩
    have b := ((BookShareHistory.exact105 _).mp ok).1
    exact ⟨b,(joint105 _ _ _ _ start prev b).mpr ⟨ok,h,l,r⟩⟩
  rintro ⟨b,w⟩
  have prev : ∀ p ∈ zs, p.reimbursed ≤ 420 := by
    obtain ⟨s,f,u,v,h⟩ := w
    exact h.2.2.1.2.1
  obtain ⟨ok,h,l,r⟩ := (joint105 _ _ _ _ start prev b).mp w
  exact ⟨⟨⟨⟨ok,h⟩,l⟩,r⟩,prev⟩

structure Result where
  share : BookShareHistory.Schedule
  choose : Choice
  guarantor : Nat
  principal : Nat

def model (start : View z) (e : Expenses) (xs : List Row) (zs : List Point) :
    Model (Requests z) Unit (View z × Journal) FilingBounds Nat Result where
  admissible a := a.cut = endDate ∧ a.knownThrough.before BookBankGap.actual.known = false ∧
    start.day ≤ a.knownThrough.day ∧ (∀ t ys n, a.history t ys n → t.day ≤ a.knownThrough.day) ∧
    (∀ p ∈ zs, p.reimbursed ≤ 420) ∧ BookShareHistory.check 450 (xs ++ BookShareHistory.entries zs) = true ∧
    constraints a.history ∧ determined e
  possible _ o := together (z := z) (fun _ _ _ => False) e xs zs o.share o.choose o.guarantor o.principal
  derives a t k n := a.history t.1 t.2 n ∧ k = sig t.1 t.2
  satisfies o k n := o.choose k = n
  gap a k := (∃ t : View z, ∃ ys, t.day ≤ a.knownThrough.day ∧ sig t ys = k) ∧
    ∃ s f u v s' f' u' v', together a.history e xs zs s f u v ∧
    together a.history e xs zs s' f' u' v' ∧ f k ≠ f' k

theorem all105 (start : View z) (e : Expenses) (xs : List Row) (zs : List Point) :
    JointlyRealizable (model start e xs zs) := by
  rintro a ⟨_,_,_,_,prev,ok,h,l⟩
  have b := ((BookShareHistory.exact105 _).mp ok).1
  obtain ⟨s,f,u,v,g,r,k,keep,all⟩ := (joint105 a.history e xs zs start prev b).mpr ⟨ok,h,l⟩
  refine ⟨⟨s,f,u,v⟩,⟨g,r,k,fun _ _ _ bad => False.elim bad,all⟩,?_⟩
  rintro ⟨t,ys⟩ _ n ⟨hit,rfl⟩
  exact keep t ys n hit

theorem live : ∃ a, (model firstDay bill [] [⟨410,25⟩,⟨420,35⟩]).admissible a ∧
    a.history firstDay (claim 7 700 true) 300 ∧ a.history nextDay (claim 7 700 true) 300 := by
  let a : Assessment (Requests minorFile) Unit :=
    ⟨requested (request 300 300),endDate,BookBankGap.actual.known,()⟩
  have time : ∀ t ys n, a.history t ys n → t.day ≤ a.knownThrough.day := by
    intro t ys n h
    change (t,ys,n) ∈ request 300 300 at h
    simp [request] at h
    rcases h with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> change _ ≤ BookBankGap.actual.known.day <;> decide
  obtain ⟨s,f,u,v,_,_,_,keep,all⟩ := (sample 300 300).mpr ⟨by decide,rfl⟩
  have ok := (select (requested (request 300 300))).mpr
    ⟨f,keep,fun t => ((full_iff ..).mp (all t)).2.1⟩
  refine ⟨a,⟨rfl,rfl,by change firstDay.day ≤ BookBankGap.actual.known.day; decide,time,by simp,by decide,ok,
    ⟨3,rfl⟩,⟨7,rfl⟩⟩,List.Mem.head _,List.Mem.tail _ (List.Mem.head _)⟩


theorem fixedAward (q : Requests minorFile) (s : BookShareHistory.Schedule) (f : Choice) (u v : Nat)
    (h : together q bill [] [⟨410,25⟩,⟨420,35⟩] s f u v) :
    bank s = 15 ∧ u = 18 ∧ v = 42 := by
  have eq := BookShareHistory.forced.2 s ⟨h.1,h.2.1,BookShareHistory.both _ h.1⟩
  obtain ⟨i,j,l,r,b,p⟩ := ((full_iff ..).mp (h.2.2.2.2 firstDay)).2.2
  change some 3 = some i at l
  change some 7 = some j at r
  rw [eq,←Option.some.inj l] at b
  rw [eq,←Option.some.inj r] at p
  exact ⟨eq,b,p⟩

end Obligations.Audit.BookSameData
