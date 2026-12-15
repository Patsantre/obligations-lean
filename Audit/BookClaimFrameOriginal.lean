import Audit.BookClaimFramePair
namespace Obligations.Audit.BookClaimFrameOriginal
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
set_option maxHeartbeats 7000000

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
variable (f : BookShareHistory.Schedule)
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

local notation "OldA" => withBank BookBankGap.actual (some (BookShareHistory.bank f)) T

local notation "OldS" => withTitle limited z.sale provedIV 5 endDate enteredIV z.acct OldA
local notation "Old" => (plus limited 1500 z.other c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 z.sale) both z.cash (withIV limited 1500 endDate z.sale provedIV OldS))))))

open BookClaimFrameArchive (Data archive)
open BookShareHistory (bank)
open BookClaimRevisedArchive (verified)
def native (o : Data z) :=
  ∃ picks, ∀ g, total g → ∀ ps, ∀ t : Day z ps,
    BookInside.certified limited (BookAfterCut.book z ps t.day) 1500 1500 z.other endDate
      t.day t.amount Terms₀ sarbash Old o picks g (BookClaimSeries.tested z (bank f) e u v)

theorem balance (h : BookShareHistory.legal 450 f) :
    BookClaimRevisedBank.delta f 400 = bank f := by
  have le := (BookShareHistory.limits 450 f h 50 420 (by decide) (by decide)).1
  change ((50-f 50 420 : Nat) : Int) = 50 - (f 50 420 : Int)
  omega

theorem amounts (h : BookShareHistory.legal 450 f) (o : Data z) (a : native z f e u v o)
    (ps : BookAfterCut.History) (t : Day z ps) :
    accepted f 400 e u v := by
  obtain ⟨_,all⟩ := a
  obtain ⟨_,_,_,test⟩ := all _ (BookFilingIdentity.totalChoice 0) ps t
  have ext := (test []).1.1.1
  have fit := ext.1.1.1.1
  have matchBank : bankAt _ = BookClaimRevisedBank.fields f 400 :=
    (BookClaimRevisedBank.unique _ _ h _).mp (by rw [balance _ h]; exact fit)
  obtain ⟨i,j,left,right,x,y⟩ := ext.2.2.2
  rw [matchBank] at x y
  rw [BookClaimRevisedCosts.costs _ _ h]
  refine ⟨i,j,left,right,?_,?_⟩
  · change ((BookClaimCausation.distribution f 400).bank : Int) + i = _ at x
    omega
  change ((BookClaimCausation.distribution f 400).principal : Int) + j = _ at y
  omega

theorem keep (h : BookShareHistory.legal 450 f) (o : Data z) (a : native z f e u v o)
    (ps : BookAfterCut.History) (t : Day z ps) :
    archive z f 400 e u v o := by
  have charges := amounts z f e u v h o a ps t
  have recheck (xs : Journal) (w : Data z) (fit : allFit Terms₀ xs sarbash Old w) :
      verified z f 400 e u v w := by
    have ok := BookClaimRevisedPlan.revisedFields Mode z.part z.objected z.intact z.yes z.seq
      (BookClaimRevisedBank.account 400) (BookClaimRevisedBank.delta f 400)
      z.other z.cash z.sale z.acct xs w (by rw [balance _ h]; exact fit)
    have bankOK := BookClaimSecurity.extract _ ok.2.1
    exact ⟨ok,ok.1.2.2.2.1.1,reconcile _ _ _ _ _ _ h charges ok.1.1,bankOK,
      fun d k ls _ _ log => criterion d _ bankOK.1 k ls log⟩
  unfold BookClaimFrameArchive.archive
  rw [balance _ h]
  obtain ⟨picks,all⟩ := a
  refine ⟨picks,?_⟩
  intro g good payments time
  obtain ⟨valid,w,ok,test⟩ := all g good payments time
  refine ⟨valid,w,ok,?_⟩
  intro xs
  exact ⟨recheck xs _ (BookAuthorArchive.fromWorld limited (BookAfterCut.book z payments time.day)
     1500 1500 z.other endDate time.day time.amount Terms₀ sarbash Old w ok xs),(test xs).2⟩

end Obligations.Audit.BookClaimFrameOriginal
