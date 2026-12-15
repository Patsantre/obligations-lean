import Audit.BookClaimReview
namespace Obligations.Audit.BookClaimBank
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

open BookClaimReview BookClaimPosting BookFilingIdentity
variable (b : Bundle) (answer : Bool)
variable (e : Expenses) (u v : Nat)
def reviewed (ps : List Posting) (f : Pick) (o : Output) :=
  BookPointBank.extended z delta e u v o ∧
  (BookPointBank.breached ((Bank) o) (recordFor b ps) f ↔ answer = true)

def allDays (ps : List Posting) (f : Pick) :=
  ∃ data picks, ∀ g, total g → ∀ payments, ∀ t : BookAfterCut.Day z payments,
    BookInside.certified limited (BookAfterCut.book z payments t.day) 1500 1500 z.other endDate
      t.day t.amount Terms₀ sarbash Cells data picks g (reviewed z delta b answer e u v ps f)

theorem lift (h : BookPointBank.shared z delta e u v) (ps : List Posting) (f : Pick)
    (yes : received ledger105 (recordFor b ps) f ↔ answer = true) :
    allDays z delta b answer e u v ps f := by
  obtain ⟨data,picks,all⟩ := h
  refine ⟨data,picks,?_⟩
  intro g tg payments t
  obtain ⟨valid,w,ok,details⟩ := all g tg payments t
  refine ⟨valid,w,ok,?_⟩
  intro journal
  obtain ⟨ext,other⟩ := details journal
  exact ⟨⟨ext,(BookPointBank.facts _ ext.2.1 _ _).trans yes⟩,other⟩

variable (xs : List BookShareHistory.Row) (zs : List BookBeneficiary.Point)
def joint :=
  ∃ core, BookCutPartial.uniform e xs zs core ∧ initial b ∧
    ∃ ps, explains (keys b) b.transfers ps ∧ sound b ps ∧ fits b.limits ps ∧
    ∃ f, history ledger105 b.seen (recordFor b ps) f ∧
      allDays minorFile (bank core.schedule) b answer e core.guarantor core.principal ps f

theorem joint105 :
    joint b answer e xs zs ↔ BookAcrossPayments.background e xs zs ∧ check b answer = true := by
  constructor
  · rintro ⟨core,un,ad,ps,rights,safe,amounts,f,feasible,data,picks,all⟩
    obtain ⟨_,_,_,fields⟩ := all _ (totalChoice 0) _ BookAfterCut.early
    obtain ⟨⟨ex,observed⟩,_⟩ := fields []
    exact ⟨(BookCutPartial.uniform105 _ _ _ firstDay).mp ⟨core,un⟩,
      (BookClaimReview.exact b _ ex.2 answer).mpr
        ⟨ad,ex.2.1,ps,rights,safe,amounts,f,feasible,observed⟩⟩
  rintro ⟨bg,test⟩
  obtain ⟨core,un,h⟩ := (BookPointBank.joint105 ..).mpr bg
  simp only [BookClaimReview.check,Bool.and_eq_true,BookClaimReview.ready_iff,List.any_eq_true,exact_versions,BookClaimPosting.test_iff,decide_eq_true_eq] at test
  obtain ⟨ad,ps,rights,amounts,possible⟩ := test
  obtain ⟨f,feasible,yes⟩ := (BookPointLinks.report ..).mpr possible
  exact ⟨core,un,ad,ps,rights,soundness b ad ps rights,amounts,f,feasible,
    lift _ _ _ _ _ _ _ h ps f ((breach_iff ..).symm.trans yes)⟩

theorem decision105 :
    joint b answer bill [] BookEditionsTests.points ↔ check b answer = true := by
  rw [joint105,and_iff_right BookAcrossPayments.bg]

theorem alternatives105 : (joint b true e xs zs ∨ joint b false e xs zs) ↔
    BookAcrossPayments.background e xs zs ∧ initial b ∧ ∃ ps, matching b ps := by
  rw [joint105,joint105,←some_answer,and_or_left]

end Obligations.Audit.BookClaimBank
