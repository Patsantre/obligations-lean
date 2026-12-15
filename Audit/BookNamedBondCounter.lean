import Audit.BookNamedBondRouteFit
namespace Obligations.Audit.BookNamedBond
open BookPrioritySheet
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
variable (ns : BookChoiceGroups.Case) (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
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
variable (r : Route) (d : DemandFacts)
local notation "Other" => add (need := missing) bondRoot (bondItem (reroute r d) ordinary _)
    (fun j h => Items j h.1)
local notation "Change" => rest TermsD Other
local notation "Keys" => refsAt (location limited endDate 8 Change)
local notation "Prog" => whole limited OutD 1500 1500 100 endDate 8 0 Change

def rerun (xs : Hist) (o : Output) :=
  ∃ localRows, Witness (BookReadings.registry Keys (BookColumns.plan Keys Prog) (fun _ => True))
    (assess (stamp endDate 8 xs) sarbash) (o,localRows)

theorem rerunExact (xs : Hist) (o : Output)
    (ok : checkedSheet basis ns part objected intact yes seq delta xs o) :
    rerun basis ns part objected intact yes seq delta r d xs o ↔
      heard (reroute r d) ordinary = .ok 1500 := by
  unfold checkedSheet BookReadings.registry at ok
  rw [RegistryIdentity.exact,BookColumns.joint,whole_exact,fits_iff] at ok
  unfold rerun BookReadings.registry
  rw [RegistryIdentity.exact,BookColumns.joint,whole_exact,fits_iff,and_iff_right ok.1,
    add_fits (need := missing) bondRoot _ _ TermsD xs sarbash rfl (leader_root bondRoot),
    routeFit _ TermsD xs o r d (columns _ _ _ _ _ _ _ _ xs o ok.2)]
  exact and_iff_left (fun q h root => ok.2 q h.1 root)

def masked (xs : Hist) (o : Output) :=
  rerun basis ns part objected intact yes seq delta .solidary d xs o ∧
  rerun basis ns part objected intact yes seq delta .subsidiary d xs o ∧
  Route.subsidiary.available d 2000 ≠ Route.solidary.available d 2000

def window (d : DemandFacts) :=
  (d.reply = .refused ∨ d.reply = .reasonableTimeExpired) ∧
    0 < d.directlyRecoverable ∧ d.directlyRecoverable ≤ 500

theorem maskedExact (xs : Hist) (o : Output)
    (ok : checkedSheet basis ns part objected intact yes seq delta xs o) :
    masked basis ns part objected intact yes seq delta d xs o ↔ window d := by
  have sol : heard (reroute .solidary d) ordinary = .ok 1500 := calculation .solidary d
  rw [masked,rerunExact _ _ _ _ _ _ _ _ _ _ _ _ ok,rerunExact _ _ _ _ _ _ _ _ _ _ _ _ ok,
    and_iff_right sol,window,← hidden,sol]

end Obligations.Audit.BookNamedBond
