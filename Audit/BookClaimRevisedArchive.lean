import Audit.BookClaimRevisedPlan
namespace Obligations.Audit.BookClaimRevisedArchive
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
variable (f : BookShareHistory.Schedule) (n : Nat)
local notation "Diff" => BookClaimRevisedBank.delta f n
local notation "Branch" => BookClaimRevisedBank.account n
local notation "A" => withBank Branch (some Diff) T

local notation "S" => withTitle limited z.sale provedIV 5 endDate enteredIV z.acct A
local notation "Cells" => (plus limited 1500 z.other c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 z.sale) both z.cash (withIV limited 1500 endDate z.sale provedIV S))))))
local notation "Terms₀" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "Output" => Full (Block.fields K String String (FinalValue F))
set_option quotPrecheck false
local notation "Work" => fun o : Output => fun i : WorkKey => Block.read K o (.inl (.inl (.inr i)))



local notation "Bank" => fun o : Output => fun i : GKey =>
  Block.read K o (.inl (.inl (.inl (.inl (.inl (.inl i))))))
open BookAfterCut (Day total)
open BookClaimRevisedCosts (accepted)
open BookClaimRevisedBank (linked reconcile)
open BookClaimPrecision (journal breach criterion)
open BookClaimScale (scale)
variable (e : Expenses) (u v : Nat)

def verified (o : Output) :=
  BookClaimRevisedPlan.fullFields Mode z.part z.objected z.intact z.yes z.seq Branch Diff o ∧
  (Work) o .court = (0 : Nat) ∧ linked f n e u v (bankAt o) ∧
  BookClaimSecurity.agrees ((Bank) o) ∧
  ∀ d k ls, BookClaimPortions.accepted d → 0 < k → journal d k ls →
    (breach ((Bank) o) k d ls ↔
      (BookClaimJournal.final (scale k (BookClaimPortions.opening d)) ls).first = 0)

def shared :=
  ∃ data picks, ∀ g, total g → ∀ payments, ∀ t : Day z payments,
    BookInside.certified limited (BookAfterCut.book z payments t.day) 1500 1500 z.other endDate
      t.day t.amount Terms₀ sarbash Cells data picks g (verified z f n e u v)

theorem transfer (start : BookSameData.View z) (h : BookShareHistory.legal 450 f)
    (charges : accepted f n e u v) : shared z f n e u v := by
  have fixed : staticRows Cells := all_static limited Q 1500 z.other c cappedOut endDate (some 16) 40 staff
    (evidence true) none ordinary both z.cash 5 z.sale provedIV enteredIV z.acct Branch (some Diff)
    K C F (till_last groupCase counter)
  have proof (xs : Journal) (o : Output) (fit : allFit Terms₀ xs sarbash Cells o) :
      verified z f n e u v o := by
    have ok := BookClaimRevisedPlan.revisedFields Mode z.part z.objected z.intact z.yes z.seq Branch Diff
      z.other z.cash z.sale z.acct xs o fit
    have bank := BookClaimSecurity.extract _ ok.2.1
    exact ⟨ok,ok.1.2.2.2.1.1,reconcile _ _ _ _ _ _ h charges ok.1.1,bank,
      fun d k ls _ _ log => criterion d _ bank.1 k ls log⟩
  have good := BookClaimRevisedPlan.range105 Mode z.part z.objected z.intact z.yes z.seq Branch Diff
    z.other start.day start.amount z.cash z.sale z.acct start.ok z.resale z.title z.doc
    (BookClaimRevisedBank.passes_check f n h)
  have base := (BookBasis.oneFile limited (ledger z) 1500 1500 z.other endDate start.day start.amount
    Terms₀ sarbash Cells rfl rfl limited_run.2.1 limited_run.2.2.1 (by decide) start.ok.dueNow fixed []).mpr
    ((BookBasis.anchor105 limited (ledger z) 1500 1500 z.other endDate start.day start.amount
      Terms₀ sarbash Cells (by decide) fixed []).mp good)
  have prior := BookAfterCutCase.prior z _ (BookFilingIdentity.totalChoice 0)
  have req : permitted start (BookFilingIdentity.chooseAt 0) :=
    ⟨prior.1 start,fun xs a ys b => prior.2 start xs a start ys b⟩
  have law := BookEffective.criterion limited (ledger z) 1500 1500 z.other endDate start.day start.amount
    Terms₀ sarbash Cells fixed (fixes (BookFilingIdentity.chooseAt 0) start)
  have old := (BookAuthorArchive.strengthen limited (ledger z) 1500 1500 z.other endDate start.day
    start.amount Terms₀ sarbash Cells _ _ proof).mpr (law.mpr ⟨base,req⟩)
  obtain ⟨data,picks,okAll⟩ := BookAfterCutTransfer.transferAll limited (ledger z) 1500 1500 z.other endDate
    start.day start.amount Terms₀ sarbash Cells (fun t : Σ ps, Day z ps => BookAfterCut.book z t.1 t.2.day)
    (fun t => t.2.day) (fun t => t.2.amount) (by decide) fixed (BookFilingIdentity.chooseAt 0)
    (verified z f n e u v) proof old (fun _ => rfl)
  exact ⟨data,picks,fun g ok ps t => okAll g ok ⟨ps,t⟩⟩

end Obligations.Audit.BookClaimRevisedArchive
