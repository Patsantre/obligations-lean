import Audit.BookJointFieldsExample
namespace Obligations.Audit.BookJointFields
open BookFill BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (d : Case Id Party r)
local notation "D" => rest d.terms d.rows
local notation "R" => refsAt (location d.p d.cut d.day D)
local notation "W" => whole d.p d.out d.a d.b d.other d.cut d.day d.amount D
local notation "F" => BookColumns.book R W
local notation "AssessD" => fun xs => assess (stamp d.cut d.day xs) r
set_option maxHeartbeats 1500000
local notation "U" => index R (paragraph Tag.suit,())
local notation "M" => registry R (BookColumns.plan R W) (domain (histories d.cut d.day) r)
local notation "L" => fun xs => lo d.amount (summaryOf d.out d.cut d.day xs)

open BookCoherence
local notation "PlanD" => BookColumns.plan R W
local notation "ScopeD" => histories d.cut d.day

variable {T : Type} (mark : Assessment (Lawsuits Id Party) Unit → (BookSuretyPayment.Key ⊕ d.X) → T)
local notation "Upper" => fun xs => hi d.amount (summaryOf d.out d.cut d.day xs)
local notation "B" => stamp d.cut d.day

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
local notation "Sol" => BookGround.fits R PlanD mark r ScopeD
local notation "KeyD" => BookSuretyPayment.Key ⊕ d.X
local notation "Req" => Subtype (@histories Id Party d.cut d.day) × (Paragraph × Unit)
local notation "FullW" => World R PlanD T

open BookJointAmounts BookJointChoice SuretyConsistency
variable {A J H S E : Type} [DecidableEq A]

open BookFill.ChargeTests
variable (n : Int) (hn : 0 ≤ n ∧ n ≤ 30)
local notation "Small" => instanceAtDate n hn false

abbrev Flag := Option (Option Nat)
def flags : List Flag := [none,some none,some (some 0),some (some 1)]
def journals (j : Source) : List BookGround.ListOfClaims :=
  [history j,[],[ChargeTests.later]]

def filing (h : BookGround.ListOfClaims) :=
  (docket (BookFill.receive cappedOut 5 partialSale) endDate 8 500 h).history

def sampleRow (x : Flag) (v : Nat) := (x,record limited 1500 1500 100 v)

def constraints (a b c : Nat) (p q : Flag) (j : Source) :
    List (Flag × Ledger) → List (Content Action)
  | [(x,l),(y,g),(z,h)] =>
    if x = y ∧ y = z ∧ (j = .first → x = p) ∧ (j = .second → y = q) ∧
       g .surviving = some 0 ∧ h .surviving = some 500 ∧
       l .credit = some 1000 ∧ l .untouched = some 100 ∧ l .repeated = some 0 ∧
       l .excess = some 0 ∧ l .closing = some 500 then
      match l .surviving with
      | some v => requirements a b c j v
      | none => []
    else []
  | _ => []

def trial (a b c : Nat) (p q : Flag) :=
  scan flags filing journals sampleRow (constraints a b c p q) inputs

theorem sameKey : filing = bounds (instanceAtDate 0 (by decide) false) := rfl

theorem sameData (u : Extras Small) (x : Flag) (v : Nat) (k : BookSuretyPayment.Key) :
    assemble Small u v (.inl k) = some ((sampleRow x v).2 k) := rfl

end Obligations.Audit.BookJointFields
