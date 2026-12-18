import Audit.BookAssentCutsLaw
import Audit.BookAssentCutsVote
namespace Obligations.Audit.BookAssentCuts
open ClaimTransfer BookAssetCuts BookPaperCuts
open Surety (Moment)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option quotPrecheck false

def charge (f : Dossier) (old new : Nat) :=
  let c : Costs Nat Nat := {expenses true false false 1 with
    fromOldAtOpening := old,fromNewAtOpening := new}
  (c.atTime f last).map fun b => (b.solidary.remaining,b.excess)

def pair (n old new : Nat) :=
  (prepare (termsFor n old new)).map (fun f => charge f old new)

theorem cashflow (n old new : Nat) :
    pair n old new = .ok (.ok (60-(old+new),old+new-60)) ∧
    charge subrogated old new = .ok (0,0) := by
  rw [pair,build]
  refine ⟨?_,rfl⟩
  rw [← (BookAssetCuts.report old new).1]
  cases decide (n-(old+new)>0) <;> rfl

theorem sameReport (n old new : Nat) :
    pair n old new = .ok (charge subrogated old new) ↔ old+new = 60 := by
  rw [(cashflow n old new).1,(cashflow n old new).2]
  simp
  omega

def duplicated (otherID : Bool) : Chain :=
  let p := subrogated.proposal
  let q := if otherID then {p with id := 93,move := {p.move with effective := tick 2}} else p
  {base := assigned,subsequent := [{proposal := q}]}

theorem duplicate :
    ((duplicated false).atTime last).map (·.account.remaining) = .error .conflict ∧
    ((duplicated true).atTime last).map (·.account.remaining) = .error .notSuccessive :=
  ⟨rfl,rfl⟩

def byLaw (excluded intent : Bool) (q : Option Nat) :=
  (insurance excluded intent q).fileThrough last last

theorem instrument (excluded intent : Bool) (q : Option Nat)
    (h : titleAt (insurance excluded intent q) = .ok (.passed,4,1)) :
    byLaw excluded intent q = .ok subrogated := by
  obtain ⟨r,a⟩ := (eligible ..).mp h
  subst q
  cases excluded <;> cases intent <;> simp at a <;> rfl

def papers (f : Dossier) :=
  ((inventory [original]).outstanding (after f) last).map List.length

theorem material (n old new : Nat) (f : Dossier) (h : prepare (termsFor n old new) = .ok f) :
    papers f = .ok 1 ∧ papers subrogated = .ok 1 ∧
    ClaimTransfer.Defences.assess (after subrogated) (ground 3) 5 last = .ok .laterGround := by
  rw [build] at h
  cases h
  cases decide (n-(old+new)>0) <;> exact ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookAssentCuts
