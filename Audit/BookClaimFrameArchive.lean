import Audit.BookClaimFrameWorld
namespace Obligations.Audit.BookClaimFrameArchive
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

open BookClaimFrame BookClaimFrameWorld
open BookClaimRevisedArchive (verified)
open BookClaimRevisedBank (fields)

abbrev Data := Output

def archive (o : Data z) :=
  ∃ picks, ∀ g, total g → ∀ ps, ∀ t : Day z ps,
    BookInside.certified limited (BookAfterCut.book z ps t.day) 1500 1500 z.other endDate
      t.day t.amount Terms₀ sarbash Cells o picks g (verified z f n e u v)

def view (o : Data z) (g : Choice) (ps : BookAfterCut.History) (t : Day z ps) (xs : Journal) :=
  setSurviving o (g (docket (BookAfterCut.book z ps t.day) endDate t.day t.amount xs).history)

theorem check (o : Data z) (a : archive z f n e u v o) (g : Choice) (ok : total g)
    (ps : BookAfterCut.History) (t : Day z ps) (xs : Journal) :
    verified z f n e u v (view z o g ps t xs) := by
  obtain ⟨_,all⟩ := a
  exact values _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (all g ok ps t) xs

theorem original (o : Data z) (a : archive z f n e u v o)
    (ps : BookAfterCut.History) (t : Day z ps) :
    bankAt o = fields f n := by
  exact (check z f n e u v o a _ (BookFilingIdentity.totalChoice 0) ps t []).2.2.1.1

def certifies (o : Data z) (picks : BookInside.Picks Cells) :=
  ∀ g, total g → ∀ ps, ∀ t : Day z ps,
    BookInside.certified limited (BookAfterCut.book z ps t.day) 1500 1500 z.other endDate
      t.day t.amount Terms₀ sarbash Cells o picks g (verified z f n e u v)


theorem realize (start : BookSameData.View z) (h : BookShareHistory.legal 450 f)
    (charges : accepted f n e u v) (o : Data z) (k : Nat) (choices : BookInside.Picks Cells)
    (init : BookInside.base limited 1500 1500 z.other Terms₀ sarbash Cells (setSurviving o k) choices) :
    certifies z f n e u v o choices := by
  have fixed : staticRows Cells := all_static limited Q 1500 z.other c cappedOut endDate (some 16) 40 staff
    (evidence true) none ordinary both z.cash 5 z.sale provedIV enteredIV z.acct Branch (some Diff)
    K C F (till_last groupCase counter)
  have proof (xs : Journal) (o : Output) (fit : allFit Terms₀ xs sarbash Cells o) :
      BookClaimRevisedArchive.verified z f n e u v o := by
    have ok := BookClaimRevisedPlan.revisedFields Mode z.part z.objected z.intact z.yes z.seq Branch Diff
      z.other z.cash z.sale z.acct xs o fit
    have bank := BookClaimSecurity.extract _ ok.2.1
    exact ⟨ok,ok.1.2.2.2.1.1,reconcile _ _ _ _ _ _ h charges ok.1.1,bank,
      fun d k ls _ _ log => criterion d _ bank.1 k ls log⟩
  obtain ⟨base,picks,all⟩ := BookClaimRevisedArchive.transfer z f n e u v start h charges
  intro g tg payments time
  apply forgetSeed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k
  exact replaceBase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide : 1500 ≤ 1500)
    fixed tg proof init ⟨base,picks,all g tg payments time⟩

variable (prior : BookShareHistory.Schedule) (m : Nat) (old : Expenses) (i j : Nat)
local notation "Prior" => BookClaimRevisedBank.account m
local notation "Old" => withBank Prior (some (BookClaimRevisedBank.delta prior m)) T
local notation "Past" => withTitle limited z.sale provedIV 5 endDate enteredIV z.acct Old
local notation "Prev" => (plus limited 1500 z.other c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 z.sale) both z.cash (withIV limited 1500 endDate z.sale provedIV Past))))))
def coordinated (o p : Data z) :=
  ∃ left : BookInside.Picks Prev, ∃ right : BookInside.Picks Cells,
    certifies z prior m old i j o left ∧ certifies z f n e u v p right ∧
    ∀ q h root, (¬ ∃ k, bankRoot k = q) → HEq (right q h root) (left q h root)

theorem matchAll (o : Data z) (start : BookSameData.View z) (ps : BookAfterCut.History) (t : Day z ps)
    (h : BookShareHistory.legal 450 f) (charges : accepted f n e u v)
    (prev : BookShareHistory.legal 450 prior) (paid : accepted prior m old i j)
    (a : archive z prior m old i j o) :
    coordinated z f n e u v prior m old i j o (setBank o (fields f n)) := by
  obtain ⟨_,before⟩ := a
  obtain ⟨k,fit,recorded⟩ := origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide : 1500 ≤ 1500)
    (before _ (BookFilingIdentity.totalChoice 0) ps t)
  obtain ⟨left,base⟩ := setup _ _ _ _ _ _ _ _ _ fit recorded
  obtain ⟨choices,changed,stable⟩ := BookClaimFrameRows.changeChoices limited Q Terms₀ 1500 z.other c cappedOut endDate
    (some 16) 40 staff (evidence true) none ordinary both z.cash 5 z.sale provedIV enteredIV z.acct
    (BookClaimRevisedBank.account m) (some (BookClaimRevisedBank.delta prior m))
    K C F (till_last groupCase counter) Branch (some Diff) sarbash _ _
    (BookClaimRevisedBank.fits f n h) left base.1
  rw [commute] at changed
  have read : BookSuretyPayment.read (setSurviving (setBank o (fields f n)) k) =
      record limited 1500 1500 z.other k := by
    rw [←recorded]
    funext key
    cases key <;> rfl
  exact ⟨left,choices,realize _ _ _ _ _ _ start prev paid o k left base,
    realize _ _ _ _ _ _ start h charges _ k choices ⟨changed,k,read⟩,stable⟩

theorem update (start : BookSameData.View z) (ps : BookAfterCut.History) (t : Day z ps)
    (h : BookShareHistory.legal 450 f) (charges : accepted f n e u v)
    (o : Data z) (a : archive z prior m old i j o) :
    archive z f n e u v (setBank o (fields f n)) := by
  obtain ⟨_,before⟩ := a
  obtain ⟨k,fit,recorded⟩ := origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide : 1500 ≤ 1500)
    (before _ (BookFilingIdentity.totalChoice 0) ps t)
  have changed := BookClaimFrameRows.changeAll limited Q Terms₀ [] 1500 z.other c cappedOut endDate
    (some 16) 40 staff (evidence true) none ordinary both z.cash 5 z.sale provedIV enteredIV z.acct
    (BookClaimRevisedBank.account m) (some (BookClaimRevisedBank.delta prior m))
    K C F (till_last groupCase counter) Branch (some Diff) sarbash _ _
    (BookClaimRevisedBank.fits f n h) fit
  rw [commute] at changed
  have read : BookSuretyPayment.read (setSurviving (setBank o (fields f n)) k) =
      record limited 1500 1500 z.other k := by
    rw [←recorded]
    funext key
    cases key <;> rfl
  obtain ⟨choices,init⟩ := setup _ _ _ _ _ _ _ _ _ changed read
  exact ⟨choices,realize _ _ _ _ _ _ start h charges _ k choices init⟩

end Obligations.Audit.BookClaimFrameArchive
