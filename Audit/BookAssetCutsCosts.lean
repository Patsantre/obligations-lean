import Audit.BookAssetCutsStock
namespace Obligations.Audit.BookAssetCuts
open ClaimTransfer SecurityPayment
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def stockFile (k : Nat) :=
  (openAt (stock k) stamp shares).toOption

def stockFee (k : Nat) :=
  (stockFile k).map fun f => costs f true false true

def early := (openAt (cash false) ⟨46,3⟩ buy).toOption.get (by decide)

theorem fees :
    costs early true false false = .ok (.article382,60,45,0) ∧
    costs (exampleFile false .ordinary) true false false = .ok (.outsideParagraph,0,0,0) ∧
    costs (exampleFile true .ordinary) true false false = .ok (.article382,60,45,0) ∧
    costs (exampleFile true .ordinary) false false false = .ok (.outsideParagraph,0,0,0) ∧
    costs (exampleFile true .ordinary) false true false = .ok (.plenum18,60,45,0) ∧
    stockFee 1 = some (.ok (.outsideParagraph,0,0,0)) ∧
    stockFee 2 = some (.error .specialLaw) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem personal {K P I : Type} [DecidableEq K] [DecidableEq P]
    (f : ClaimTransfer.File K P I) (s : ClaimTransfer.Account K P f.claim.quantity)
    (h : f.claim.character ≠ .ordinary) :
    (f.move s).map (fun v => (v.holder,v.remaining,v.finding)) =
      .ok (s.holder,s.remaining,BookPersonal.reason f s) := by
  rw [BookPersonal.unchanged f s h]
  rfl

theorem noShift :
    title (cash true) stamp buy .otherInseparable = some (.personal,2,1,true) ∧
    title (cash false) stamp buy .otherInseparable = some (.noExistingBalance,2,0,true) ∧
    costs (exampleFile true .otherInseparable) true false false = .ok (.outsideParagraph,0,0,0) :=
  ⟨rfl,rfl,rfl⟩

open BookCosts (Expense rises net savings)
def vector (basis old next : Nat) :=
  let b := BookCosts.ledger basis old next
  (b.solidary.remaining,b.excess)

theorem mask (xs : List Expense) (old next : Nat) :
    ((vector (rises xs) old next).1 = (vector (net xs) old next).1 ∧
      vector (rises xs) old next ≠ vector (net xs) old next) ↔
      0 < savings xs ∧ 0 < rises xs ∧ rises xs ≤ old+next := by
  simp only [vector,Ne,Prod.mk.injEq,BookCosts.outstanding]
  have h := BookCosts.both xs old next
  dsimp only at h
  rw [BookCosts.outstanding] at h
  rw [h]
  omega

def details : List Expense := [⟨80,20⟩,⟨10,40⟩]

theorem report (old next : Nat) :
    vector (rises details) old next = (60-(old+next),old+next-60) ∧
    vector (net details) old next = (30-(old+next),old+next-30) := by
  simp only [vector,(BookCosts.balance _).1,BookCosts.ledger,CostBalance.excess]
  exact ⟨rfl,rfl⟩

end Obligations.Audit.BookAssetCuts
