import Audit.BookRemedyRegisterWindow
namespace Obligations.Audit.BookRemedyRegister
open BookFill BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open Composition Paragraphs ParagraphSources RegistryIdentity
open BookPaymentLiabilityTests (c)
open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable (ns : Mail) (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
local notation "Q" => ctx policy
local notation "TermsD" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "F" => finish part objected intact yes seq
local notation "T" => Block.add bundle (rows ns) (closeRows F bundle lastGroup)
local notation "A" => withBank BookBankGap.actual (some delta) T
local notation "S" => withTitle limited splitSale provedIV 5 endDate enteredIV paidIV A
local notation "OutD" => receive cappedOut 5 splitSale
local notation "Items" => (plus limited 1500 100 c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary OutD both 1200 (withIV limited 1500 endDate splitSale provedIV S))))))
local notation "D" => rest TermsD Items
local notation "R" => refsAt (location limited endDate 8 D)
local notation "W" => whole limited OutD 1500 1500 100 endDate 8 0 D
local notation "PlanD" => BookColumns.plan R W
local notation "ScopeD" => BookChronology.histories endDate 8
local notation "TagD" => Documents.docketKey cappedOut endDate 8 0 5 splitSale
local notation "Hist" => BookChronology.Lawsuits String String

open BookAuthorArchive (tailOne tailGroup)
open BookRemedies
local notation "Output" => Full (Block.fields bundle String String (FinalValue F))
local notation "Worlds" => BookCoherence.World R PlanD (Option SuretyConsistency.FilingBounds)
local notation "Read" => BookCoupled.read limited OutD 1500 1500 100 endDate 8 0 TermsD sarbash Items
local notation "OK" => fun w => ∀ b, ScopeD b → ∀ i, BookCoherence.answers R PlanD TagD sarbash b i w
local notation "Ans" => fun w xs => Block.read bundle ((Read) w xs)


def writes (sheets : Hist → Output) :=
  ∃ w : Worlds, (OK) w ∧ ∀ xs, (Read) w xs = sheets xs

theorem sameSource (ys : Mail)
    (eq : required .defective ns = required .defective ys) : rows ns = rows ys := by
  unfold rows source question
  rw [eq]

theorem sameSheets (ys : Mail) (sheets : Hist → Output)
    (eq : required .defective ns = required .defective ys) :
    writes ns part objected intact yes seq delta sheets ↔
    writes ys part objected intact yes seq delta sheets := by
  unfold writes
  rw [sameSource ns ys eq]

variable (f : File) (g : Option Goods) (a : Account)

def realizes (sheets : Hist → Output) :=
  certified ns part objected intact yes seq delta ∧ writes ns part objected intact yes seq delta sheets ∧
    ∀ xs, report ns part objected intact yes seq f g a (bundle.read (sheets xs))

theorem existsSheets : archive ns part objected intact yes seq delta f g a ↔
    ∃ sheets, realizes ns part objected intact yes seq delta f g a sheets := by
  constructor
  · rintro ⟨cert,w,ok,r⟩
    exact ⟨(Read) w,cert,⟨w,ok,fun _ => rfl⟩,r⟩
  rintro ⟨s,cert,⟨w,ok,e⟩,r⟩
  refine ⟨cert,w,ok,fun xs => ?_⟩
  have t := r xs
  rw [← e xs] at t
  exact t

theorem withSheets (archiveOK : archive ns part objected intact yes seq delta f g a)
    (s : Hist → Output) (h : writes ns part objected intact yes seq delta s) :
    realizes ns part objected intact yes seq delta f g a s := by
  refine ⟨archiveOK.1,h,?_⟩
  obtain ⟨w,ok,e⟩ := h
  obtain ⟨bank,result⟩ := (exact105 ..).mp archiveOK
  intro xs
  rw [← e xs]
  exact (reportExact ns part objected intact yes seq delta f g a _
    (fromArchive ns part objected intact yes seq delta w ok xs) bank).mpr result

variable (pre mid post : Mail)
def common :=
  ∃ sheets : Hist → Output, ∀ ys, Reorder mid ys →
    realizes (pre ++ ys ++ post) part objected intact yes seq delta f g a sheets

theorem allOrders : common part objected intact yes seq delta f g a pre mid post ↔
    ∀ ys, Reorder mid ys → archive (pre ++ ys ++ post) part objected intact yes seq delta f g a := by
  constructor
  · rintro ⟨s,h⟩ ys r
    exact (existsSheets ..).mpr ⟨s,h ys r⟩
  intro h
  have base := h mid (.keep mid)
  obtain ⟨s,_,write,_⟩ := (existsSheets ..).mp base
  refine ⟨s,fun ys r => withSheets _ _ _ _ _ _ _ _ _ _ (h ys r) s ?_⟩
  have eq := ((exact105 ..).mp base).2.1.symm.trans ((exact105 ..).mp (h ys r)).2.1
  exact (sameSheets _ part objected intact yes seq delta _ s eq).mp write

end Obligations.Audit.BookRemedyRegister
