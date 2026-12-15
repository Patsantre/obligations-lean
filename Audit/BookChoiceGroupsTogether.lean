import Audit.BookChoiceGroupsComplete
namespace Obligations.Audit.BookChoiceGroups
open BookFill BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open Composition Paragraphs ParagraphSources RegistryIdentity
open BookPaymentLiabilityTests (c)
open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable (ns : BookChoiceGroups.Case) (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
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

theorem sameSource (ys : Case) (menuEq : ns.menu = ys.menu) (actorEq : ns.person = ys.person)
    (eq : selected ns = selected ys) : rows ns = rows ys := by
  unfold rows source question
  rw [menuEq,actorEq,eq]

theorem sameSheets (ys : Case) (sheets : Hist → Output)
    (menuEq : ns.menu = ys.menu) (actorEq : ns.person = ys.person) (eq : selected ns = selected ys) :
    writes ns part objected intact yes seq delta sheets ↔
    writes ys part objected intact yes seq delta sheets := by
  unfold writes
  rw [sameSource ns ys menuEq actorEq eq]

variable (f : File) (g : Option Pick) (a : Account)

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

open ChoiceOfPerformance
variable (m : Menu) (mail : Mail) (gs : Grants)
def shared :=
  ∃ p, satisfies gs p ∧ ∃ sheets : Hist → Output, ∀ ys, Reorder mail ys →
    realizes ⟨m,p,ys⟩ part objected intact yes seq delta f g a sheets

theorem shared105 : shared part objected intact yes seq delta f g a m mail gs ↔
    ¬ collision gs ∧ stable part objected intact yes seq delta f g a m mail gs := by
  constructor
  · rintro ⟨p,sat,s,h⟩
    refine ⟨fun c => (conflict gs).mp c ⟨p,sat⟩,?_⟩
    intro q u ys r
    rw [← (agrees ..).mp sat q u]
    exact (existsSheets ..).mpr ⟨s,h ys r⟩
  rintro ⟨c,h⟩
  obtain ⟨p,sat⟩ := Classical.byContradiction fun bad => c ((conflict gs).mpr bad)
  obtain ⟨q,u⟩ := nonempty gs
  have inP : p ∈ persons gs := ((agrees ..).mp sat q u).symm ▸ u
  have base := h p inP mail (.keep _)
  obtain ⟨s,_,write,_⟩ := (existsSheets ..).mp base
  refine ⟨p,sat,s,fun ys r => withSheets _ _ _ _ _ _ _ _ _ _ (h p inP ys r) s ?_⟩
  have eq := ((exact105 ..).mp base).2.1.symm.trans ((exact105 ..).mp (h p inP ys r)).2.1
  exact (sameSheets ⟨m,p,mail⟩ part objected intact yes seq delta ⟨m,p,ys⟩ s rfl rfl eq).mp write

def accepted := (resolve gs).isSome && uniform delta f g a m mail gs

theorem accepted105 : accepted delta f g a m mail gs = true ↔
    shared part objected intact yes seq delta f g a m mail gs := by
  rw [accepted,Bool.and_eq_true,shared105,← unresolved,← every105]
  cases resolve gs <;> simp

end Obligations.Audit.BookChoiceGroups
