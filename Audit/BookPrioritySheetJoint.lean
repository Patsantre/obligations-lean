import Audit.BookPrioritySheetRead
namespace Obligations.Audit.BookPrioritySheet
open BookChoiceGroups
open BookFill BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open Composition Paragraphs ParagraphSources RegistryIdentity
variable (basis : Basis)
open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
local notation "Q" => ctx policy
local notation "TermsD" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "F" => finish part objected intact yes seq
local notation "T" => Block.add bundle (rows ns) (closeRows F bundle lastGroup)
local notation "A" => withBank BookBankGap.actual (some delta) T
local notation "S" => withTitle limited splitSale provedIV 5 endDate enteredIV paidIV A
local notation "OutD" => receive cappedOut 5 splitSale
local notation "Items" => (plus limited 1500 100 (contract basis) (withCharges limited Q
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

open PartialPerformanceConsistency ChoiceOfPerformance
variable (l : Limits) (f : File) (g : Option Pick) (a : Account)
variable (y : Option Outcome) (z : Option Positions)
variable (m : Menu) (mail : BookChoiceGroups.Mail) (gs : Grants) (casesOf : Basis → Limits → Prop)

def joint :=
  ∃ p, satisfies gs p ∧ ∃ sheets : Hist → Output,
    writes basis ⟨m,p,mail⟩ part objected intact yes seq delta sheets ∧
    ∀ b u, casesOf b u → ∀ ys, Reorder mail ys →
      supports b ⟨m,p,ys⟩ part objected intact yes seq delta u f g a y z sheets

def agree := ∀ b u, casesOf b u → y = answer b ∧ z = result u .sarbash part

theorem joint105 (member : casesOf basis l) :
    joint basis part objected intact yes seq delta f g a y z m mail gs casesOf ↔
      shared part objected intact yes seq delta f g a m mail gs ∧ agree part y z casesOf := by
  rw [shared105]
  constructor
  · rintro ⟨p,sat,s,_,all⟩
    refine ⟨⟨fun bad => (conflict gs).mp bad ⟨p,sat⟩,?_⟩,?_⟩
    · intro q u ys perm
      rw [← (agrees ..).mp sat q u,exact105]
      obtain ⟨r,_,_,rest⟩ := supportRead _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (all basis l member ys perm)
      exact ⟨r,rest⟩
    intro b u ok
    obtain ⟨_,e,t,_⟩ := supportRead _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (all b u ok mail (.keep _))
    exact ⟨e,t⟩
  rintro ⟨⟨no,all⟩,law⟩
  obtain ⟨p,sat⟩ := Classical.byContradiction fun bad => no ((conflict gs).mpr bad)
  obtain ⟨q,mem⟩ := nonempty gs
  have hp : p ∈ persons gs := ((agrees ..).mp sat q mem).symm ▸ mem
  obtain ⟨range,old,_⟩ := (exact105 ..).mp (all p hp mail (.keep _))
  obtain ⟨s,w⟩ := writeAll basis ⟨m,p,mail⟩ part objected intact yes seq delta
    ((bounds105 ..).mpr range)
  refine ⟨p,sat,s,w,?_⟩
  intro b u ok ys perm
  obtain ⟨_,new,other⟩ := (exact105 ..).mp (all p hp ys perm)
  obtain ⟨pay,exit⟩ := law b u ok
  refine ⟨(bounds105 ..).mpr range,?_⟩
  intro xs
  have fit := transfer basis ⟨m,p,mail⟩ part objected intact yes seq delta b ⟨m,p,ys⟩
    ((law basis l member).1.symm.trans pay) rfl rfl (old.symm.trans new) xs (s xs)
    (original _ _ _ _ _ _ _ _ _ w xs)
  exact ⟨fit,(recordExact b ⟨m,p,ys⟩ part objected intact yes seq delta u f g a y z _
    (checkedRows _ _ _ _ _ _ _ _ _ _ fit) range).mpr ⟨pay,exit,new,other⟩⟩

end Obligations.Audit.BookPrioritySheet
