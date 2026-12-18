import Audit.BookAssentCutsComplete
import Audit.BookRecordingTests
namespace Obligations.Audit.BookDateCuts
open ClaimTransfer ClaimTransfer.Future ClaimTransfer.Formality
open BookAssetCuts BookPaperCuts BookAssentCuts
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def origin : Right Nat Nat Item :=
  {claim := {assigned.claim with quantity := 30},contract := 101,category := 7,
   arose := ⟨46,2⟩,available := ⟨46,2⟩,exercise := {maturity := .fixed ⟨50,50,Nat.le_refl _⟩}}

def upstream (law : Bool) : Dossier :=
  {(if law then subrogated else assigned) with payments := [wire 1]}

def purchased : Right Nat Nat Item :=
  {origin with claim := {assigned.claim with creditor := 4},available := tick 1,acquiredUnder := some 91}

def resale (k : Nat) : Deal Nat Nat Item :=
  {id := 92,assignor := 4,assignee := 5,agreed := ⟨48,1⟩,
   description := {contract := some 101,selection := .register 9},clock := .notBefore (tick k)}

def evidence (fixed known : Nat) : Register Nat :=
  {completeThrough := last,designations := [⟨92,9,101,tick fixed,tick known⟩]}

def ref : Reference Nat Nat := ⟨101,92,4,5,some [101]⟩
def facts (kind : EntryKind) (day : Nat) (medium : Medium := .paper true) : FileFacts Nat Nat :=
  {source := 101,originalForm := some .written,originalRegistry := some 8,
   agreed := ⟨48,1⟩,completeThrough := last,formSettledOn := some (tick 7),
   instruments := [⟨ref,⟨48,1⟩,tick 7,medium⟩],entries := [⟨ref,8,kind,tick day⟩],
   writingRule := .expressInvalidity}

def normal := facts .registered 9
def raw (law : Bool) (cut asOf : Moment) :=
  (resale 3).afterPurchase origin (upstream law) (evidence 2 6) cut asOf

theorem source (law : Bool) :
    origin.acquired (upstream law) = .ok purchased ∧
    (raw law (tick 0) last).map Prod.fst = .ok .notAcquired ∧
    (raw law (tick 2) last).map Prod.fst = .ok .awaitingTransfer ∧
    (raw law (tick 3) (tick 5)).map Prod.fst = .error .identityEvidence ∧
    (raw law (tick 3) (tick 6)).map Prod.fst = .ok (.identified .futureAcquisition (tick 3)) ∧
    (normal.futureThrough (resale 3) purchased {register := evidence 2 6} last last).map
      Snapshot.stage = .error (.inl .differentSource) := by
  cases law <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookDateCuts
