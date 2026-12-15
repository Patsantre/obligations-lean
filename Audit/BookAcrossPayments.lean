import Audit.BookNetReceipts
namespace Obligations.Audit.BookAcrossPayments
open BookDoubt BookSameData
open BookAuthorArchive
open BookFill BookFill.ChargeTests BookCoercion
variable (z : BookSameData.Facts)
local notation "Mode" => BookCoercion.Reading.author
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
local notation "Q" => ctx policy
local notation "G" => securityBlock String
local notation "P" => snd2.suspension.get (by rfl)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

local notation "H" => combineSource (guarantee String) (priceBlock String) (distinctPrice String)
  revised (priceSource invoice true 50)

open BookCashContractTests (j)
local notation "M" => successionBlock String
local notation "N" => combineSource G (pathBlock String) (pathApart String) H (pathRows continued invoice j)
local notation "J" => pluralBlock groupCase
local notation "Y" => combineSource M (groupBlock groupCase) (groupApart groupCase) N (groupSource groupCase)
local notation "Z" => workBundle groupCase
local notation "U" => combineSource J (workBlock String) (workApart groupCase) Y (workSource (job Mode))

local notation "E" => exchangeBundle groupCase
local notation "O" => combineSource Z (exchangeBlock String) (exchangeApart groupCase) U (exchangeSource returned)
local notation "K" => tillBundle groupCase counter
local notation "C" => combineSource E (tillBlock counter) (tillApart groupCase counter) O (tillSource counter)

open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment

local notation "F" => finish z.part z.objected z.intact z.yes z.seq
local notation "T" => Block.add K C (closeRows F K (till_last groupCase counter))
variable (delta : Int)
local notation "A" => withBank BookBankGap.actual (some delta) T

local notation "S" => withTitle limited z.sale provedIV 5 endDate enteredIV z.acct A
local notation "Cells" => (plus limited 1500 z.other c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 z.sale) both z.cash (withIV limited 1500 endDate z.sale provedIV S))))))
local notation "Terms₀" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "Output" => Full (Block.fields K String String (FinalValue F))
set_option quotPrecheck false
local notation "Work" => fun o : Output => fun i : WorkKey => Block.read K o (.inl (.inl (.inr i)))



open BookInsideCase (checks)
open BookAfterCut (History Day Policy fresh total follows coherent project realizes Wants)
open BookBeneficiary (Point)
open BookShareHistory (Row bank)
variable (e : Expenses) (u v : Nat) (f : Choice)

def sharedEvery :=
  ∃ data picks, ∀ g, total g → ∀ payments, ∀ t : Day z payments,
    BookInside.certified limited (BookAfterCut.book z payments t.day) 1500 1500 z.other endDate
      t.day t.amount Terms₀ sarbash Cells data picks g (checks z delta e u v)

theorem moveAll (start : BookSameData.View z)
    (h : ∀ t : BookSameData.View z, BookSameData.full t e delta u v f) :
    sharedEvery z delta e u v := by
  have fixed : staticRows Cells := all_static limited Q 1500 z.other c cappedOut endDate (some 16) 40 staff
    (evidence true) none ordinary both z.cash 5 z.sale provedIV enteredIV z.acct BookBankGap.actual (some delta)
    K C F (till_last groupCase counter)
  have net := (BookDoubt.match_iff _ _ _ _ _ _ _ _ _ e.eq).mp (h start).2.2
  have proof (xs : Journal) (o : Output) (g : allFit Terms₀ xs sarbash Cells o) :
      checks z delta e u v o := by
    have ok := revisedFields Mode z.part z.objected z.intact z.yes z.seq delta z.other z.cash
      z.sale z.acct xs o g
    exact ⟨⟨ok,ok.1.2.2.2.1.1⟩,BookAnnex.combine ok.1.1 net⟩
  obtain ⟨data,picks,okAll⟩ := BookAfterCutTransfer.transferAll limited (ledger z) 1500 1500 z.other endDate start.day
    start.amount Terms₀ sarbash Cells (fun t : Σ ps, Day z ps => BookAfterCut.book z t.1 t.2.day)
    (fun t => t.2.day) (fun t => t.2.amount) (by decide) fixed f (checks z delta e u v)
    proof (h start).1 (fun _ => rfl)
  exact ⟨data,picks,fun g ok ps t => okAll g ok ⟨ps,t⟩⟩

def shared :=
  ∃ data picks, ∀ payments, ∀ t : Day z payments,
    BookInside.certified limited (BookAfterCut.book z payments t.day) 1500 1500 z.other endDate
      t.day t.amount Terms₀ sarbash Cells data picks f (checks z delta e u v)

theorem move (start : BookSameData.View z) (ok : total f)
    (h : ∀ t : BookSameData.View z, BookSameData.full t e delta u v f) :
    shared z delta e u v f := by
  obtain ⟨data,picks,all⟩ := moveAll z delta e u v f start h
  exact ⟨data,picks,all f ok⟩

open BookAfterCut (Query usable extend below lo hi)
open SuretyConsistency (FilingBounds)
variable (xs : List Row) (zs : List Point) (r : Policy)

def background :=
  (∀ p ∈ zs, p.reimbursed ≤ 420) ∧
  BookShareHistory.check 450 (xs ++ BookShareHistory.entries zs) = true ∧ determined e

def outcome (q : Query) (o : BookSameData.Result) :=
  total o.choose ∧ follows r o.choose ∧ (∀ x n, q x n → o.choose x = n) ∧
  BookSameData.together (z := z) (fixes o.choose) e xs zs o.share o.choose o.guarantor o.principal ∧
  shared z (bank o.share) e o.guarantor o.principal o.choose

def possible (q : Query) :=
  (∀ x ∈ xs ++ BookShareHistory.entries zs, BookShareHistory.bounded 450 x) ∧
  ∃ o, outcome z e xs zs r q o

theorem joint105 (start : BookSameData.View z) (q : Query) (valid : ∀ x n, q x n → usable x) :
    possible z e xs zs r q ↔ background e xs zs ∧ coherent r q := by
  constructor
  · rintro ⟨bounds,o,a,b,h,w,_⟩
    have prev := w.2.2.1.2.1
    obtain ⟨x,_,d⟩ := (BookSameData.joint105 _ e xs zs start prev bounds).mp
      ⟨o.share,o.choose,o.guarantor,o.principal,w⟩
    exact ⟨⟨prev,x,d⟩,(BookAfterCut.extend r q valid).mpr ⟨o.choose,a,b,h⟩⟩
  rintro ⟨⟨prev,x,d⟩,c⟩
  have bounds := ((BookShareHistory.exact105 _).mp x).1
  obtain ⟨g,ok,b,h⟩ := (BookAfterCut.extend r q valid).mp c
  have req := BookAfterCutCase.prior z g ok
  obtain ⟨s,_,l,m,a,w,k,_,all⟩ := (BookSameData.joint105 (fixes g) e xs zs start prev bounds).mpr
    ⟨x,req,d⟩
  have updated (t : BookSameData.View z) : BookSameData.full t e (bank s) l m g := by
    obtain ⟨range,_,fees⟩ := (full_iff ..).mp (all t)
    exact (full_iff ..).mpr ⟨range,⟨req.1 t,fun a n b m => req.2 t a n t b m⟩,fees⟩
  exact ⟨bounds,⟨s,g,l,m⟩,ok,b,h,⟨a,w,k,fun _ _ _ t => t,updated⟩,
    move z _ e _ _ g start ok updated⟩

open BookAfterCut (key reachable)
open BookAfterCutOrder (reading)
open BookEditions (Document alternatives)
open BookEffective (legal)
open BookNetReceipts (Receipt post)
open PaymentComponents (Debt)

structure Version (z : Facts) (d : Debt) where
  receipts : List Receipt
  ordered : BookNetReceipts.proper receipts
  t : Day z (post d receipts)
  docs : List Document

variable {z : Facts} {d : Debt}
def keys (a : Version z d) :=
  (alternatives a.t.day a.docs).map (reading a.t)

theorem validKey (a : Version z d) (x : FilingBounds) (h : x ∈ keys a) : usable x := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact reachable _ _

abbrev Prior (z : Facts) (d : Debt) := Version z d → Nat → Prop
abbrev Review (z : Facts) (d : Debt) := Version z d → Prop
def priorKeys (p : Prior z d) : Query := fun x n => ∃ a, p a n ∧ x ∈ keys a
def current (a : Review z d) (x : FilingBounds) := ∃ v, a v ∧ x ∈ keys v
def combine (p : Prior z d) (a : Review z d) (n : Nat) : Query :=
  fun x m => priorKeys p x m ∨ (current a x ∧ m = n)

def permittedBy (p : Prior z d) (a : Review z d) (n : Nat) :=
  (∀ x, current a x → lo x ≤ n ∧ n ≤ hi x) ∧
  (∀ x y m, priorKeys p x m → current a y → below r x y → m ≤ n) ∧
  (∀ x y m, current a x → priorKeys p y m → below r x y → n ≤ m)

theorem separate (p : Prior z d) (a : Review z d) (n : Nat) :
    coherent r (combine p a n) ↔ coherent r (priorKeys p) ∧ permittedBy r p a n := by
  constructor
  · rintro ⟨v,h⟩
    exact ⟨⟨fun x m b => v x m (.inl b),fun x m y k b c => h x m y k (.inl b) (.inl c)⟩,
      fun x b => v x n (.inr ⟨b,rfl⟩),
      fun x y m b c => h x m y n (.inl b) (.inr ⟨c,rfl⟩),
      fun x y m b c => h x n y m (.inr ⟨b,rfl⟩) (.inl c)⟩
  rintro ⟨⟨v,h⟩,u,l,g⟩
  constructor
  · rintro x m (b|⟨b,rfl⟩)
    · exact v x m b
    exact u x b
  rintro x m y k (b|⟨b,rfl⟩) (c|⟨c,rfl⟩) rel
  · exact h x m y k b c rel
  · exact l x y m b c rel
  · exact g x y k b c rel
  exact Nat.le_refl _

def accepted (p : Prior z d) (a : Review z d) (n : Nat) :=
  BookNetReceipts.linked d z ∧
  (∀ v : Version z d, ∀ day, Security.totalBy (BookAfterCutOrder.loan z (post d v.receipts) day).payments day +
    (BookNetReceipts.balance d day v.receipts).principal =
    Security.totalBy (BookAfterCutOrder.past z).payments day + d.principal) ∧
  possible z e xs zs r (combine p a n)

theorem interval105 (start : BookSameData.View z) (p : Prior z d) (a : Review z d) (n : Nat) :
    accepted e xs zs r p a n ↔ BookNetReceipts.linked d z ∧ background e xs zs ∧
      coherent r (priorKeys p) ∧ permittedBy r p a n := by
  have valid : ∀ x m, combine p a n x m → usable x := by
    rintro x m (⟨v,_,h⟩|⟨⟨v,_,h⟩,_⟩) <;> exact validKey v _ h
  rw [accepted,joint105 _ _ _ _ _ start _ valid,separate]
  exact and_congr Iff.rfl (and_iff_right (fun v day => BookNetReceipts.posted _ _ day z v.ordered))

def lowerRule (p : Prior z d) (a : Review z d) (k : Nat) :=
  (∃ x, current a x ∧ lo x = k) ∨ (∃ x y, priorKeys p x k ∧ current a y ∧ below r x y)
def upperRule (p : Prior z d) (a : Review z d) (k : Nat) :=
  (∃ x, current a x ∧ hi x = k) ∨ (∃ x y, current a x ∧ priorKeys p y k ∧ below r x y)

theorem limits (p : Prior z d) (a : Review z d) (n : Nat) :
    permittedBy r p a n ↔ (∀ k, lowerRule r p a k → k ≤ n) ∧ (∀ k, upperRule r p a k → n ≤ k) := by
  constructor
  · rintro ⟨v,h,g⟩
    constructor
    · rintro k (⟨x,b,rfl⟩|⟨x,y,b,c,t⟩)
      · exact (v x b).1
      exact h x y k b c t
    rintro k (⟨x,b,rfl⟩|⟨x,y,b,c,t⟩)
    · exact (v x b).2
    exact g x y k b c t
  rintro ⟨l,u⟩
  exact ⟨fun x b => ⟨l _ (.inl ⟨x,b,rfl⟩),u _ (.inl ⟨x,b,rfl⟩)⟩,
    fun x y m b c t => l _ (.inr ⟨x,y,b,c,t⟩),fun x y m b c t => u _ (.inr ⟨x,y,b,c,t⟩)⟩

theorem width105 (start : BookSameData.View z) (p : Prior z d) (a : Review z d) (w : Nat) :
    (∃ n, accepted e xs zs r p a n ∧ accepted e xs zs r p a (n+w)) ↔
    BookNetReceipts.linked d z ∧ background e xs zs ∧ coherent r (priorKeys p) ∧
    ∀ l u, lowerRule r p a l → upperRule r p a u → l+w ≤ u := by
  simp only [interval105 _ _ _ _ start,limits]
  constructor
  · rintro ⟨n,⟨h,b,c,l,_⟩,_,_,_,_,u⟩
    exact ⟨h,b,c,fun x y hx hy => Nat.le_trans (Nat.add_le_add_right (l x hx) _) (u y hy)⟩
  rintro ⟨h,b,c,ok⟩
  by_cases used : ∃ x, current a x
  · obtain ⟨x,hx⟩ := used
    let bound := fun n => ∀ k, lowerRule r p a k → k ≤ n
    have top : bound (hi x) := by
      intro k hk
      have q := ok k (hi x) hk (.inl ⟨x,hx,rfl⟩)
      omega
    obtain ⟨n,l,minimal⟩ := BookSharedHistory.minimum bound _ top
    have up (u) (hu : upperRule r p a u) : n+w ≤ u := by
      have wu := ok (lo x) u (.inl ⟨x,hx,rfl⟩) hu
      have cap := minimal (u-w) (fun k hk => by have := ok k u hk hu; omega)
      omega
    exact ⟨n,⟨h,b,c,l,fun k hk => Nat.le_trans (Nat.le_add_right ..) (up k hk)⟩,
      h,b,c,fun k hk => Nat.le_trans (l k hk) (Nat.le_add_right ..),up⟩
  have free (n : Nat) : (∀ k, lowerRule r p a k → k ≤ n) ∧ (∀ k, upperRule r p a k → n ≤ k) := by
    constructor
    · rintro k (⟨x,f,_⟩|⟨_,x,_,f,_⟩) <;> exact False.elim (used ⟨x,f⟩)
    rintro k (⟨x,f,_⟩|⟨x,_,f,_⟩) <;> exact False.elim (used ⟨x,f⟩)
  exact ⟨0,⟨h,b,c,free _⟩,h,b,c,free _⟩

theorem exists105 (start : BookSameData.View z) (p : Prior z d) (a : Review z d) :
    (∃ n, accepted e xs zs r p a n) ↔
    BookNetReceipts.linked d z ∧ background e xs zs ∧ coherent r (priorKeys p) ∧
    ∀ l u, lowerRule r p a l → upperRule r p a u → l ≤ u := by
  simpa using width105 e xs zs r start p a 0

theorem gap105 (start : BookSameData.View z) (p : Prior z d) (a : Review z d) :
    (∃ n m, accepted e xs zs r p a n ∧ accepted e xs zs r p a m ∧ n < m) ↔
    BookNetReceipts.linked d z ∧ background e xs zs ∧ coherent r (priorKeys p) ∧
    ∀ l u, lowerRule r p a l → upperRule r p a u → l < u := by
  constructor
  · rintro ⟨n,m,h,k,lt⟩
    obtain ⟨link,b,c,low⟩ := (interval105 _ _ _ _ start p a n).mp h
    obtain ⟨_,_,_,u⟩ := (interval105 _ _ _ _ start p a m).mp k
    exact ⟨link,b,c,fun x y hx hy => Nat.lt_of_le_of_lt (((limits _ _ _ _).mp low).1 x hx)
      (Nat.lt_of_lt_of_le lt (((limits _ _ _ _).mp u).2 y hy))⟩
  intro h
  obtain ⟨n,l,u⟩ := (width105 e xs zs r start p a 1).mpr h
  exact ⟨n,n+1,l,u,Nat.lt_succ_self _⟩

open BookJointChoice (bind_mem)
variable (ps : List (Version z d × Nat)) (vs : List (Version z d))
def fixed : Prior z d := fun v n => (v,n) ∈ ps
def pending : Review z d := fun v => v ∈ vs
def old := ps.bind fun p => (keys p.1).map fun x => (x,p.2)
def now := vs.bind keys

theorem memOld (x : FilingBounds) (m : Nat) :
    (x,m) ∈ old ps ↔ priorKeys (fixed ps) x m := by
  rw [old,bind_mem]
  constructor
  · rintro ⟨⟨v,n⟩,h,b⟩
    obtain ⟨y,k,eq⟩ := List.mem_map.mp b
    cases eq
    exact ⟨v,h,k⟩
  rintro ⟨v,h,k⟩
  exact ⟨(v,m),h,List.mem_map.mpr ⟨x,k,rfl⟩⟩

theorem memNow (x : FilingBounds) : x ∈ now vs ↔ current (pending vs) x := bind_mem

def lows :=
  (now vs).map BookAfterCut.lo ++
    ((old ps).filter fun b => (now vs).any fun y => decide (below r b.1 y)).map Prod.snd
def highs :=
  (now vs).map BookAfterCut.hi ++
    ((old ps).filter fun b => (now vs).any fun x => decide (below r x b.1)).map Prod.snd

private theorem app (x : Nat) (a b : List Nat) : x ∈ a ++ b ↔ x ∈ a ∨ x ∈ b := by
  induction a with
  | nil => simp
  | cons y ys ih => simp only [List.cons_append,List.mem_cons,ih,or_assoc]

theorem memLow (k : Nat) : k ∈ lows r ps vs ↔ lowerRule r (fixed ps) (pending vs) k := by
  simp only [lows,app,List.mem_map,List.mem_filter,List.any_eq_true,
    decide_eq_true_iff,memNow,lowerRule]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨⟨x,m⟩,⟨h,y,u,b⟩,rfl⟩
    exact ⟨x,y,(memOld ..).mp h,u,b⟩
  rintro ⟨x,y,h,u,b⟩
  exact ⟨(x,k),⟨(memOld ..).mpr h,y,u,b⟩,rfl⟩

theorem memHigh (k : Nat) : k ∈ highs r ps vs ↔ upperRule r (fixed ps) (pending vs) k := by
  simp only [highs,app,List.mem_map,List.mem_filter,List.any_eq_true,
    decide_eq_true_iff,memNow,upperRule]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨⟨y,m⟩,⟨h,x,u,b⟩,rfl⟩
    exact ⟨x,y,u,(memOld ..).mp h,b⟩
  rintro ⟨x,y,u,h,b⟩
  exact ⟨(y,k),⟨(memOld ..).mpr h,x,u,b⟩,rfl⟩

def consistent :=
  (old ps).all fun x => decide (legal x.1 x.2) &&
    (old ps).all fun y => decide (below r x.1 y.1 → x.2 ≤ y.2)

theorem previous : consistent r ps = true ↔ coherent r (priorKeys (fixed ps)) := by
  simp only [consistent,List.all_eq_true,Bool.and_eq_true,decide_eq_true_iff]
  constructor
  · intro h
    exact ⟨fun x n b => (h (x,n) ((memOld ..).mpr b)).1,
      fun x n y m b c => (h (x,n) ((memOld ..).mpr b)).2 (y,m) ((memOld ..).mpr c)⟩
  rintro h ⟨x,n⟩ b
  exact ⟨h.1 _ _ ((memOld ..).mp b),fun ⟨y,m⟩ c => h.2 _ _ _ _ ((memOld ..).mp b) ((memOld ..).mp c)⟩

def check (w : Nat) :=
  consistent r ps && (lows r ps vs).all fun l => (highs r ps vs).all fun u => decide (l+w ≤ u)

theorem decision105 (start : BookSameData.View z) (link : BookNetReceipts.linked d z)
    (bg : background e xs zs) (w : Nat) :
    check r ps vs w = true ↔ ∃ n, accepted e xs zs r (fixed ps) (pending vs) n ∧
      accepted e xs zs r (fixed ps) (pending vs) (n+w) := by
  rw [width105 _ _ _ _ start,and_iff_right link,and_iff_right bg]
  simp only [check,Bool.and_eq_true,previous,List.all_eq_true,decide_eq_true_iff,memLow,memHigh]
  exact and_congr Iff.rfl ⟨fun h l u b c => h l b u c,fun h l b u c => h l u b c⟩

open BookNetReceipts (opening payment first dayS dayP)
open BookSameData (minorFile firstDay bill)
open BookEditionsTests (doc points base)
open PaymentComponents (Priority statutory)
def intermediate : PaymentComponents.Priority := ⟨.costs,.principal,.useInterest,by decide⟩
def dayM : Day minorFile (post opening (payment intermediate)) := ⟨9,350,by decide,rfl⟩

abbrev Example := Version minorFile opening
def sVersion (docs : List Document) : Example := ⟨payment statutory,⟨by decide,trivial⟩,dayS,docs⟩
def pVersion (docs : List Document) : Example := ⟨payment first,⟨by decide,trivial⟩,dayP,docs⟩
def mVersion (docs : List Document) : Example := ⟨payment intermediate,⟨by decide,trivial⟩,dayM,docs⟩

def issue := [doc 7 500 []]
def margins := [sVersion issue,pVersion issue]
def allThree := mVersion issue :: margins
def recorded := [(mVersion issue,200)]

theorem bg : background bill [] points := base.2

theorem span (p : List (Example × Nat)) (a : List Example) (w : Nat) :
    check r p a w = true ↔ ∃ n, accepted bill [] points r (fixed p) (pending a) n ∧
      accepted bill [] points r (fixed p) (pending a) (n+w) :=
  decision105 bill [] points r p a firstDay rfl bg w

theorem range300 :
    check r [] allThree 300 = true ∧ check r [] allThree 301 = false := by
  cases r <;> decide

theorem different :
    check .common recorded margins 300 = true ∧
    check .common recorded allThree 0 = true ∧ check .common recorded allThree 1 = false ∧
    check .ordered recorded margins 0 = true ∧ check .ordered recorded margins 1 = false := by
  decide

theorem unique105 (n : Nat) :
    accepted bill [] points r (fixed recorded) (pending allThree) n ↔ n = 200 := by
  have ok : check r recorded allThree 0 = true := by cases r <;> decide
  obtain ⟨m,h,_⟩ := (span r recorded allThree 0).mp ok
  have eq (k) (a : accepted bill [] points r (fixed recorded) (pending allThree) k) : k = 200 := by
    obtain ⟨_,_,_,o,_,_,ans,_⟩ := a
    let x := BookAfterCutOrder.reading dayM (BookEditions.extreme 9 false issue)
    have mem : x ∈ keys (mVersion issue) :=
      List.mem_map.mpr ⟨_,BookEditions.member _ _ _,rfl⟩
    have l := ans x 200 (.inl ⟨mVersion issue,List.Mem.head _,mem⟩)
    have u := ans x k (.inr ⟨⟨mVersion issue,List.Mem.head _,mem⟩,rfl⟩)
    exact u.symm.trans l
  exact ⟨eq n,fun e => (e.trans (eq m h).symm).symm ▸ h⟩

def covers (a b : Review z d) :=
  (∀ x, current a x → current b x) ∧
  ∀ y, current b y → ∃ x t, current a x ∧ current a t ∧ below r x y ∧ below r y t

theorem reduce105 (p : Prior z d) (a b : Review z d) (h : covers r a b) (n : Nat) :
    accepted e xs zs r p a n ↔ accepted e xs zs r p b n := by
  have valid (q : Review z d) (x) (m : current q x) : usable x := by
    obtain ⟨v,_,mem⟩ := m
    exact validKey v _ mem
  unfold accepted possible outcome
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun o => ?_)))
  refine and_congr Iff.rfl (and_congr_right fun ord => and_congr ?_ Iff.rfl)
  constructor
  · rintro fix x m (old|⟨c,rfl⟩)
    · exact fix x m (.inl old)
    obtain ⟨l,u,hl,hu,s,t⟩ := h.2 x c
    have lb := ord l x (valid a l hl) (valid b x c) s
    have ub := ord x u (valid b x c) (valid a u hu) t
    rw [fix l _ (.inr ⟨hl,rfl⟩)] at lb
    rw [fix u _ (.inr ⟨hu,rfl⟩)] at ub
    exact Nat.le_antisymm ub lb
  rintro fix x m (old|⟨c,rfl⟩)
  · exact fix x m (.inl old)
  exact fix x _ (.inr ⟨h.1 x c,rfl⟩)

open BookAfterCutOrder (leState paid)
open BookNetReceipts (balance cashBy)
def principal (v : Version z d) := (balance d v.t.day v.receipts).principal

def less (u v : Version z d) := u.t.day = v.t.day ∧ u.docs = v.docs ∧
  u.t.amount ≤ v.t.amount ∧ principal u ≤ principal v

theorem orderKeys (u v : Version z d) (h : less u v) (docs : List BookAfterCut.Revision) :
    below .ordered (reading u.t docs) (reading v.t docs) := by
  obtain ⟨day,_,cap,pr⟩ := h
  have pp : paid z (post d v.receipts) v.t.day ≤ paid z (post d u.receipts) u.t.day := by
    have a := BookNetReceipts.posted d u.receipts u.t.day z u.ordered
    have b := BookNetReceipts.posted d v.receipts v.t.day z v.ordered
    unfold BookAfterCutOrder.paid
    unfold principal at pr
    rw [day] at a pr ⊢
    omega
  have comp (t : Nat) (p q : History) (more : paid z q t ≤ paid z p t)
      (a b : State) (le : leState a b) :
      leState (BookAfterCutOrder.run z p t docs a) (BookAfterCutOrder.run z q t docs b) := by
    induction docs generalizing a b with
    | nil => exact le
    | cons x _ ih =>
      apply ih (BookAfterCutOrder.update z p t (BookAfterCut.version t x) a)
        (BookAfterCutOrder.update z q t (BookAfterCut.version t x) b)
      unfold BookAfterCutOrder.update
      split
      · exact le
      unfold leState at *
      split <;> dsimp only <;> omega
  have k : leState (BookAfterCutOrder.run z (post d u.receipts) u.t.day docs ⟨0,0,0⟩)
      (BookAfterCutOrder.run z (post d v.receipts) v.t.day docs ⟨0,0,0⟩) := by
    rw [day] at pp ⊢
    exact comp _ _ _ pp _ _ ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  rw [←BookAfterCutOrder.summary u.t docs,←BookAfterCutOrder.summary v.t docs] at k
  exact ⟨cap,k.2.1,k.2.2,k.1⟩

theorem extremes105 (p : Prior z d) (a : Review z d) (u v : Version z d)
    (left : a u) (right : a v) (between : ∀ y, a y → less u y ∧ less y v) (n : Nat) :
    accepted e xs zs .ordered p (pending [u,v]) n ↔ accepted e xs zs .ordered p a n := by
  apply reduce105
  constructor
  · rintro x ⟨w,m,h⟩
    simp [pending] at m
    rcases m with rfl|rfl
    · exact ⟨_,left,h⟩
    exact ⟨_,right,h⟩
  rintro x ⟨w,m,h⟩
  obtain ⟨docs,b,rfl⟩ := List.mem_map.mp h
  obtain ⟨l,k⟩ := between w m
  have x : docs ∈ alternatives u.t.day u.docs := by rw [l.1,l.2.1]; exact b
  have y : docs ∈ alternatives v.t.day v.docs := by rw [←k.1,←k.2.1]; exact b
  exact ⟨_,_,⟨u,by simp [pending],List.mem_map.mpr ⟨_,x,rfl⟩⟩,
    ⟨v,by simp [pending],List.mem_map.mpr ⟨_,y,rfl⟩⟩,orderKeys _ _ l docs,orderKeys _ _ k docs⟩

theorem priority105 (p : Prior z d) (a : Review z d) (u v : Version z d)
    (left : a u) (right : a v) (cash : Nat)
    (same : ∀ y, a y → y.t.day = u.t.day ∧ y.docs = u.docs ∧ cashBy y.t.day y.receipts = cash ∧
      u.t.amount ≤ y.t.amount ∧ y.t.amount ≤ v.t.amount)
    (low : principal u = d.principal - cash)
    (high : principal v = d.principal - (cash - (d.costs + d.useInterest))) (n : Nat) :
    accepted e xs zs .ordered p (pending [u,v]) n ↔ accepted e xs zs .ordered p a n := by
  apply extremes105 _ _ _ _ _ _ _ left right
  intro y hy
  obtain ⟨day,docs,eq,l,h⟩ := same y hy
  obtain ⟨date,files,_⟩ := same v right
  have bound := BookNetReceipts.bounds d y.receipts y.t.day
  rw [eq,←low,←high] at bound
  exact ⟨⟨day.symm,docs.symm,l,bound.1⟩,day.trans date.symm,docs.trans files.symm,h,bound.2⟩

def interestFirst : PaymentComponents.Priority := ⟨.useInterest,.principal,.costs,by decide⟩
def costsSecond : PaymentComponents.Priority := ⟨.useInterest,.costs,.principal,by decide⟩
def costsLast : PaymentComponents.Priority := ⟨.principal,.useInterest,.costs,by decide⟩
def six (docs : List Document) : List Example :=
  [pVersion docs,mVersion docs,sVersion docs,
    ⟨payment interestFirst,⟨by decide,trivial⟩,⟨9,400,by decide,rfl⟩,docs⟩,
    ⟨payment costsSecond,⟨by decide,trivial⟩,⟨9,450,by decide,rfl⟩,docs⟩,
    ⟨payment costsLast,⟨by decide,trivial⟩,⟨9,300,by decide,rfl⟩,docs⟩]

theorem exhaustive (docs : List Document) (p : PaymentComponents.Priority) :
    ∃ v ∈ six docs, v.receipts = payment p ∧ v.t.day = 9 ∧ v.docs = docs := by
  obtain ⟨x,y,z,a,b,c⟩ := p
  cases x <;> cases y <;> cases z <;> try contradiction
  all_goals simp only [six,List.mem_cons,List.not_mem_nil,or_false]
  all_goals first
    | exact ⟨_,.inl rfl,rfl,rfl,rfl⟩
    | exact ⟨_,.inr (.inl rfl),rfl,rfl,rfl⟩
    | exact ⟨_,.inr (.inr (.inl rfl)),rfl,rfl,rfl⟩
    | exact ⟨_,.inr (.inr (.inr (.inl rfl))),rfl,rfl,rfl⟩
    | exact ⟨_,.inr (.inr (.inr (.inr (.inl rfl)))),rfl,rfl,rfl⟩
    | exact ⟨_,.inr (.inr (.inr (.inr (.inr rfl)))),rfl,rfl,rfl⟩

theorem six105 (docs : List Document) (p : Prior minorFile opening) (n : Nat) :
    accepted e xs zs .ordered p (pending [pVersion docs,sVersion docs]) n ↔
      accepted e xs zs .ordered p (pending (six docs)) n := by
  refine priority105 e xs zs p (pending (six docs)) (pVersion docs) (sVersion docs)
    (by simp [pending,six]) (by simp [pending,six]) 400 ?_ rfl rfl n
  intro v h
  simp only [pending,six,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals refine ⟨rfl,rfl,rfl,?_,?_⟩
  all_goals simp only [pVersion,sVersion,mVersion,dayP,dayS,dayM] <;> decide

end Obligations.Audit.BookAcrossPayments
