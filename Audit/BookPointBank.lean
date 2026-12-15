import Audit.BookPointLinks
namespace Obligations.Audit.BookPointBank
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

def recorded (y : Result) (a : BookText.Event String (String × String)) :=
  (y .packet).1 = .ok (.complete (BookBank.sent ledger105) (BookBank.arrived ledger105)) ∧
  a = demand ledger105

def breached (y : Result) (rs : List BookPointLinks.Receipt) (f : Pick) :=
  ¬ BookText.satisfies (conduct ledger105 rs f) (recorded y)

theorem facts (y : Result) (b : bankFacts y) (rs : List BookPointLinks.Receipt) (f : Pick) :
    breached y rs f ↔ received ledger105 rs f := by
  have eq : recorded y = (fun a => a = demand ledger105) := by
    funext a
    exact propext (and_iff_right b.1)
  rw [breached,eq]
  exact breach_iff _ _ _

def classified (y : Result) :=
  bankFacts y ∧ ∀ seen rs, separate rs →
    (∀ f, BookText.satisfies (conduct ledger105 rs f) BookText.policy) ∧
    (∀ v : Bool, (∃ f, history ledger105 seen rs f ∧ (breached y rs f ↔ v = true)) ↔
      verdict ledger105 seen rs ≠ some (!v)) ∧
    (verdict ledger105 seen rs = some true ↔
      ∀ f, allows ledger105 seen rs f → breached y rs f) ∧
    (verdict ledger105 seen rs = some false ↔
      ∀ f, allows ledger105 seen rs f → ¬ breached y rs f) ∧
    (verdict ledger105 seen rs = none ↔
      (∃ f, allows ledger105 seen rs f ∧ breached y rs f) ∧
      (∃ g, allows ledger105 seen rs g ∧ ¬ breached y rs g))

theorem classify (y : Result) (b : bankFacts y) : classified y := by
  refine ⟨b,?_⟩
  intro seen rs _
  refine ⟨consistent _ _,?_,?_⟩
  · intro v
    have eq := report ledger105 seen rs v
    simp only [breach_iff] at eq
    simp only [facts y b]
    exact eq
  simp only [facts y b]
  exact ⟨settled ..,BookPointLinks.short ..,BookPointLinks.gap ..⟩

variable (e : Expenses) (u v : Nat)
def extended (o : Output) :=
  checks z delta e u v o ∧ classified ((Bank) o)

theorem extract (o : Output) (h : checks z delta e u v o) : extended z delta e u v o :=
  ⟨h,classify _ (inFile _ h.1.1.2.1)⟩

def shared :=
  ∃ data picks, ∀ g, total g → ∀ payments, ∀ t : BookAfterCut.Day z payments,
    BookInside.certified limited (BookAfterCut.book z payments t.day) 1500 1500 z.other endDate
      t.day t.amount Terms₀ sarbash Cells data picks g (extended z delta e u v)

theorem liftEvery (h : BookAcrossPayments.sharedEvery z delta e u v) :
    shared z delta e u v := by
  obtain ⟨data,picks,all⟩ := h
  refine ⟨data,picks,?_⟩
  intro g tg ps t
  obtain ⟨valid,w,ok,details⟩ := all g tg ps t
  exact ⟨valid,w,ok,fun xs => ⟨extract _ _ _ _ _ _ (details xs).1,(details xs).2⟩⟩

variable (xs : List BookShareHistory.Row) (zs : List BookBeneficiary.Point)
def linked (core : BookFilingFamily.Core) :=
  BookCutPartial.uniform e xs zs core ∧
  shared minorFile (bank core.schedule) e core.guarantor core.principal

theorem joint105 :
    (∃ core, linked e xs zs core) ↔ BookAcrossPayments.background e xs zs := by
  rw [←BookCutPartial.uniform105 _ _ _ firstDay]
  constructor
  · exact fun ⟨core,h⟩ => ⟨core,h.1⟩
  rintro ⟨core,h⟩
  exact ⟨core,h,liftEvery _ _ _ _ _ (h .common).1.2.1⟩

theorem witness105 : ∃ core, linked bill [] BookEditionsTests.points core :=
  (joint105 ..).mpr BookAcrossPayments.bg

end Obligations.Audit.BookPointBank
