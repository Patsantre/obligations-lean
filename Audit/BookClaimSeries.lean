import Audit.BookClaimPortions
namespace Obligations.Audit.BookClaimSeries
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




open BookPointLinks
open BookUnified (ledger105)
open BookInsideCase (checks)
open BookShareHistory (bank)
open BookAfterCut (total)
local notation "Bank" => fun o : Output => fun i : GKey =>
  Block.read K o (.inl (.inl (.inl (.inl (.inl (.inl i))))))
abbrev Result := (guarantee String).values


open BookClaimPortions BookClaimDivision BookClaimJournal
variable (e : Expenses) (u v : Nat)
def resolved (y : Result) (d : BookClaimPortions.Case) (ls : List BookClaimDivision.Line) :=
  let a := opening d
  let parts := portions d.rows ls
  (BookClaimReview.carried ∧ checked a d.rows ls) ∧ balanced a d.rows ls ∧
  (∀ events, BookClaimDefence.connected (bundle d) events) ∧
  (∀ x ∈ (bundle d).files, BookClaimOpening.rights BookClaimReview.start d.seen x) ∧
  BookPointLinks.separate parts ∧
  verdict ledger105 d.seen parts = some (decide ((final a ls).first = 0)) ∧
  ∀ f, allows ledger105 d.seen parts f →
    (BookPointBank.breached y parts f ↔ (final a ls).first = 0)

theorem resolution (y : Result) (bankOK : bankFacts y) (d : BookClaimPortions.Case)
    (ls : List BookClaimDivision.Line) (ok : accepted d) (h : follows (opening d) d.rows ls) :
    resolved y d ls := by
  have sure := complete d ls h ok
  refine ⟨⟨BookClaimReview.carry,certify _ _ _ h⟩,conservation _ _ _ h,fun events => BookClaimDefence.extend _ events ok.1,
    ?_,sure.1,verdict_exact d ls h ok,?_⟩
  · intro x m
    exact (BookClaimOpening.claims _ _ x
      ((BookClaimOpening.accepted_iff ..).mpr (ok.1.2.2.1 _ m))).2.1
  intro f a
  exact (BookPointBank.facts y bankOK _ f).trans (sure.2 f a)

def tested (o : Output) :=
  BookPointBank.extended z delta e u v o ∧
  ∀ d ls, accepted d → follows (opening d) d.rows ls → resolved ((Bank) o) d ls

def shared :=
  ∃ data picks, ∀ g, total g → ∀ payments, ∀ t : BookAfterCut.Day z payments,
    BookInside.certified limited (BookAfterCut.book z payments t.day) 1500 1500 z.other endDate
      t.day t.amount Terms₀ sarbash Cells data picks g (tested z delta e u v)

theorem lift (h : BookPointBank.shared z delta e u v) : shared z delta e u v := by
  obtain ⟨data,picks,all⟩ := h
  refine ⟨data,picks,?_⟩
  intro g tg payments t
  obtain ⟨valid,w,ok,details⟩ := all g tg payments t
  refine ⟨valid,w,ok,?_⟩
  intro journal
  obtain ⟨ext,other⟩ := details journal
  exact ⟨⟨ext,resolution _ ext.2.1⟩,other⟩

variable (xs : List BookShareHistory.Row) (zs : List BookBeneficiary.Point)
def uniform (core : BookFilingFamily.Core) :=
  BookCutPartial.uniform e xs zs core ∧
  shared minorFile (bank core.schedule) e core.guarantor core.principal

theorem uniform105 :
    (∃ core, uniform e xs zs core) ↔ BookAcrossPayments.background e xs zs := by
  constructor
  · rintro ⟨core,h,_⟩
    exact (BookCutPartial.uniform105 _ _ _ firstDay).mp ⟨core,h⟩
  intro bg
  obtain ⟨core,h,all⟩ := (BookPointBank.joint105 ..).mpr bg
  exact ⟨core,h,lift _ _ _ _ _ all⟩

variable (d : BookClaimPortions.Case) (ls : List BookClaimDivision.Line) (answer : Bool)
def joint :=
  ∃ core, uniform e xs zs core ∧ accepted d ∧ follows (opening d) d.rows ls ∧
    ∃ y, bankFacts y ∧ resolved y d ls ∧
      ∀ f, allows ledger105 d.seen (portions d.rows ls) f →
        (BookPointBank.breached y (portions d.rows ls) f ↔ answer = true)

theorem joint105 :
    joint e xs zs d ls answer ↔ BookAcrossPayments.background e xs zs ∧
      solve d = some (.ok ls) ∧ ((final (opening d) ls).first = 0 ↔ answer = true) := by
  rw [solves]
  constructor
  · rintro ⟨core,u,ok,h,y,_,facts,a⟩
    have m := (extremes ledger105 d.seen (portions d.rows ls)).1
    exact ⟨(uniform105 ..).mp ⟨core,u⟩,⟨ok,h⟩,(facts.2.2.2.2.2.2 _ m).symm.trans (a _ m)⟩
  rintro ⟨bg,⟨ok,h⟩,answerEq⟩
  obtain ⟨core,u⟩ := (uniform105 ..).mpr bg
  refine ⟨core,u,ok,h,?_⟩
  obtain ⟨_,_,all⟩ := u.2
  obtain ⟨_,_,_,fields⟩ := all _ (BookFilingIdentity.totalChoice 0) _ BookAfterCut.early
  obtain ⟨⟨ext,each⟩,_⟩ := fields []
  have a := each d ls ok h
  exact ⟨_,ext.2.1,a,fun f m => (a.2.2.2.2.2.2 f m).trans answerEq⟩

end Obligations.Audit.BookClaimSeries
