import Audit.BookPaperCutsComplete
import Audit.BookPointClaimsTitle
namespace Obligations.Audit.BookAssentCuts
open ClaimTransfer BookAssetCuts BookPaperCuts
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

abbrev Item := SecurityPayment.Asset Nat
abbrev Offer := Admission.Case Nat Nat Item
abbrev Legal := Statutory.Case Nat Nat Item

def issue (exclude intent : Bool) : Statutory.Basis Nat :=
  .performance (.insurance true true exclude intent) 500

def receipt (qty : Option Nat) : Statutory.Credit Nat Nat Item :=
  ⟨501,91,101,500,4,2,.money 7,tick 1,1,qty⟩

def insurance (exclude intent : Bool) (qty : Option Nat) : Legal :=
  {ledger := (chain true).base,basis := issue exclude intent,
   receipts := {entries := [receipt qty,receipt qty],completeThrough := some (tick 1)}}

def titleAt (c : Legal) :=
  (c.atTime last last).map fun a => (a.finding,a.holder,a.holderBalance)

def termsFor (n old new : Nat) : Offer :=
  {ledger := (chain true).base,covenant := .advance 7 n,
   costs := some {expenses true false false 1 with fromOldAtOpening := old,fromNewAtOpening := new}}

def prepare (c : Offer) := c.fileThrough last last

def saleTitle (c : Offer) := do
  let f ← prepare c
  let a ← (f.atTime last).mapError Admission.Problem.core
  return (a.finding,a.holder,a.holderBalance)

def after (f : Dossier) : Chain :=
  {base := {f with payments := [wire 1]},subsequent := [{proposal := nextDeal}]}

def trail (f : Dossier) := do
  let c := after f
  let s ← c.atTime last
  let a ← c.adviceAt last
  let os ← (inventory []).outstanding c last
  return (s.stages.map Stage.quantity,s.account.holder,s.account.remaining,a,os.length)

def subrogated : Dossier :=
  ((insurance true true (some 1)).fileThrough last last).toOption.get (by decide)

def assigned : Dossier := (prepare (termsFor 60 10 5)).toOption.get (by decide)

theorem branches :
    titleAt (insurance true true (some 1)) = .ok (.passed,4,1) ∧
    titleAt (insurance true false (some 1)) = .ok (.noEvent,2,1) ∧
    titleAt (insurance false false (some 1)) = .ok (.passed,4,1) ∧
    titleAt (insurance true true none) = .error .allocation ∧
    titleAt (insurance true true (some 2)) = .error .allocation ∧
    titleAt (insurance true true (some 0)) = .ok (.noEvent,2,1) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem commonTrail :
    trail assigned = .ok ([1,1],5,0,finalAdvice,2) ∧
    trail subrogated = .ok ([1,1],5,0,finalAdvice,2) ∧
    costs assigned true false false = .ok (.article382,60,45,0) ∧
    costs subrogated true false false = .ok (.outsideParagraph,0,0,0) ∧
    ({ledger := subrogated} : Offer).review last = .error .notCession :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookAssentCuts
