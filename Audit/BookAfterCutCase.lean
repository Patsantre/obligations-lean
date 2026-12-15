import Audit.BookAfterCutTransfer
namespace Obligations.Audit.BookAfterCutCase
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
variable (payments : History) (e : Expenses) (u v : Nat) (f : Choice)

def moving :=
  ∃ data picks, ∀ t : Day z payments,
    BookInside.certified limited (BookAfterCut.book z payments t.day) 1500 1500 z.other endDate
      t.day t.amount Terms₀ sarbash Cells data picks f (checks z delta e u v)

theorem move (start : BookSameData.View z) (ok : total f)
    (h : ∀ t : BookSameData.View z, BookSameData.full t e delta u v f) :
    moving z delta payments e u v f := by
  have fixed : staticRows Cells := all_static limited Q 1500 z.other c cappedOut endDate (some 16) 40 staff
    (evidence true) none ordinary both z.cash 5 z.sale provedIV enteredIV z.acct BookBankGap.actual (some delta)
    K C F (till_last groupCase counter)
  have net := (BookDoubt.match_iff _ _ _ _ _ _ _ _ _ e.eq).mp (h start).2.2
  have proof (xs : Journal) (o : Output) (g : allFit Terms₀ xs sarbash Cells o) :
      checks z delta e u v o := by
    have ok := revisedFields Mode z.part z.objected z.intact z.yes z.seq delta z.other z.cash
      z.sale z.acct xs o g
    exact ⟨⟨ok,ok.1.2.2.2.1.1⟩,BookAnnex.combine ok.1.1 net⟩
  exact BookAfterCutTransfer.transfer limited (ledger z) 1500 1500 z.other endDate start.day
    start.amount Terms₀ sarbash Cells (fun t : Day z payments => BookAfterCut.book z payments t.day)
    (fun t => t.day) (fun t => t.amount) (by decide) fixed f ok (checks z delta e u v)
    proof (h start).1 (fun _ => rfl)

theorem prior (ok : total f) : constraints (z := z) (fixes f) := by
  constructor
  · intro t ys n h
    rw [←show f (sig t ys) = n from h]
    exact ok _ ((BookChronology.range endDate t.day t.amount _ _).mp
      (endpoints endDate t.day t.amount _ (summary_ok (ledger z) endDate t.day ys).2).1).2
  intro t ys n w zs m a b eq
  exact a.symm.trans ((congrArg f eq).trans b)

variable (xs : List Row) (zs : List Point) (r : Policy)
def result (q : Wants z payments) (s : BookShareHistory.Schedule) (g : Choice) (l m : Nat) :=
  total g ∧ follows r g ∧ realizes q g ∧
  BookSameData.together (z := z) (fixes g) e xs zs s g l m ∧
  moving z (bank s) payments e l m g

theorem joint105 (start : BookSameData.View z) (q : Wants z payments)
    (prev : ∀ p ∈ zs, p.reimbursed ≤ 420)
    (bounds : ∀ x ∈ xs ++ BookShareHistory.entries zs, BookShareHistory.bounded 450 x) :
    (∃ s g l m, result z payments e xs zs r q s g l m) ↔
    BookShareHistory.check 450 (xs ++ BookShareHistory.entries zs) = true ∧
    coherent r (project q) ∧ determined e := by
  constructor
  · rintro ⟨s,g,l,m,a,b,c,h,_⟩
    obtain ⟨x,_,d⟩ := (BookSameData.joint105 _ e xs zs start prev bounds).mp ⟨s,g,l,m,h⟩
    exact ⟨x,(BookAfterCut.exact r q).mpr ⟨g,a,b,c⟩,d⟩
  rintro ⟨x,c,d⟩
  obtain ⟨g,ok,b,h⟩ := (BookAfterCut.exact r q).mp c
  obtain ⟨s,g',l,m,a,w,k,_,all⟩ := (BookSameData.joint105 (fixes g) e xs zs start prev bounds).mpr
    ⟨x,prior z g ok,d⟩
  have updated (t : BookSameData.View z) : BookSameData.full t e (bank s) l m g := by
    obtain ⟨range,_,fees⟩ := (full_iff ..).mp (all t)
    have req := prior z g ok
    exact (full_iff ..).mpr ⟨range,⟨req.1 t,fun a n b m => req.2 t a n t b m⟩,fees⟩
  exact ⟨s,g,l,m,ok,b,h,⟨a,w,k,fun _ _ _ t => t,updated⟩,
    move z _ payments e _ _ g start ok updated⟩


def solved (q : Wants z payments) :=
  fresh payments ∧
  (∀ x ∈ xs ++ BookShareHistory.entries zs, BookShareHistory.bounded 450 x) ∧
  ∃ s g l m, result z payments e xs zs r q s g l m

def decision (ts : BookAfterCut.Batch z payments) :=
  payments.all (fun a => decide (endDate.day < a.day)) &&
  BookAfterCut.test r ts &&
  BookShareHistory.check 450 (xs ++ BookShareHistory.entries zs) &&
  zs.all (fun p => decide (p.reimbursed ≤ 420)) &&
  (BookAnnex.cost e.g e.x e.a).isSome && (BookAnnex.cost e.g e.y e.b).isSome

theorem decision105 (start : BookSameData.View z) (ts : BookAfterCut.Batch z payments) :
    decision z payments e xs zs r ts = true ↔ solved z payments e xs zs r (BookAfterCut.asks ts) := by
  have someCost (a : Option Nat) : a.isSome = true ↔ ∃ n, a = some n := by cases a <;> simp
  simp only [decision,Bool.and_eq_true,someCost,List.all_eq_true,decide_eq_true_iff,BookAfterCut.test_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨fresh',co⟩,ok⟩,prev⟩,l⟩,m⟩
    have b := ((BookShareHistory.exact105 _).mp ok).1
    exact ⟨fresh',b,(joint105 _ _ _ _ _ _ start _ prev b).mpr ⟨ok,co,l,m⟩⟩
  rintro ⟨a,b,w⟩
  have prev : ∀ p ∈ zs, p.reimbursed ≤ 420 := by
    obtain ⟨s,g,l,m,_,_,_,h,_⟩ := w
    exact h.2.2.1.2.1
  obtain ⟨ok,h,l,m⟩ := (joint105 _ _ _ _ _ _ start _ prev b).mp w
  exact ⟨⟨⟨⟨⟨a,h⟩,ok⟩,prev⟩,l⟩,m⟩

open SuretyConsistency (FilingBounds)
def model (start : BookSameData.View z) :
    Model (Wants z payments) Unit (Day z payments × Journal) FilingBounds Nat BookSameData.Result where
  admissible a := a.cut = endDate ∧ a.knownThrough.before BookBankGap.actual.known = false ∧
    start.day ≤ a.knownThrough.day ∧ (∀ t ys n, a.history t ys n → t.day ≤ a.knownThrough.day) ∧
    fresh payments ∧ (∀ p ∈ zs, p.reimbursed ≤ 420) ∧
    BookShareHistory.check 450 (xs ++ BookShareHistory.entries zs) = true ∧
    coherent r (project a.history) ∧ determined e
  possible _ o := result z payments e xs zs r (fun _ _ _ => False)
    o.share o.choose o.guarantor o.principal
  derives a t k n := a.history t.1 t.2 n ∧ k = BookAfterCut.key t.1 t.2
  satisfies o k n := o.choose k = n
  gap a k := (∃ t : Day z payments, ∃ ys, t.day ≤ a.knownThrough.day ∧ BookAfterCut.key t ys = k) ∧
    ∃ s g l m s' g' l' m', result z payments e xs zs r a.history s g l m ∧
      result z payments e xs zs r a.history s' g' l' m' ∧ g k ≠ g' k

theorem all105 (start : BookSameData.View z) :
    JointlyRealizable (model z payments e xs zs r start) := by
  rintro a ⟨_,_,_,_,_,prev,ok,h,k⟩
  have b := ((BookShareHistory.exact105 _).mp ok).1
  obtain ⟨s,g,l,m,t,ord,keep,w⟩ := (joint105 _ _ _ _ _ _ start a.history prev b).mpr ⟨ok,h,k⟩
  refine ⟨⟨s,g,l,m⟩,⟨t,ord,fun _ _ _ bad => False.elim bad,w⟩,?_⟩
  rintro ⟨v,ys⟩ _ n ⟨hit,rfl⟩
  exact keep v ys n hit

open BookAfterCut (payments9 early late requests revised)
def accepted (p : Policy) (ts : BookAfterCut.Batch minorFile payments9) :=
  decision minorFile payments9 bill [] [⟨410,25⟩,⟨420,35⟩] p ts

theorem instance105 :
    solved minorFile payments9 bill [] [⟨410,25⟩,⟨420,35⟩] r
      (BookAfterCut.asks (requests (revised 3 9 700 200) 400 200)) := by
  apply (decision105 _ _ _ _ _ r firstDay _).mp
  cases r <;> decide

theorem balance105 (q : Wants minorFile payments9) (s : BookShareHistory.Schedule)
    (g : Choice) (l m : Nat)
    (ok : result minorFile payments9 bill [] [⟨410,25⟩,⟨420,35⟩] r q s g l m) :
    bank s = 15 ∧ l = 18 ∧ m = 42 :=
  fixedAward _ _ _ _ _ ok.2.2.2.1

end Obligations.Audit.BookAfterCutCase
