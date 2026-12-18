import Audit.BookIncomingCutsClock
namespace Obligations.Audit.BookIncomingCuts
open DebtAssumption BookPaperCuts BookRiskCuts
open BookAssetCuts (last)
open BookPriceCuts (debt)
open BookAssentCuts (Item)
open Surety (Moment)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option quotPrecheck false

def counter (owner amount : Nat) : ClaimTransfer.Claim Nat Nat Item :=
  ⟨102,5,owner,.money 7,amount,true,.ordinary⟩
def offset (e p prior mine : Bool) (q n : Nat) :=
  (file e p prior).setoff 7 (counter (if mine then 7 else 1) q) n true last last
def used (e p mine : Bool) (q n : Nat) :=
  if mine then min (debt e p) (min q n) else 0

variable (e p prior mine : Bool) (q n : Nat)
theorem payments :
    offset e p prior mine q n = .ok ⟨if mine then .ownClaim else .belongsToAnother,
      debt e p - used e p mine q n,q - used e p mine q n⟩ := by
  obtain ⟨s,h,k⟩ := witness e p prior
  cases mine
  · have t := BookInvoke.another _ _ _ _ _ h rfl (counter 1 q) n true (by change (1 : Nat) ≠ 7; decide)
    rw [k] at t
    exact t
  · have t := BookInvoke.own _ _ _ _ _ h rfl (counter 7 q) n rfl rfl (by change (102 : Nat) ≠ 101; decide) rfl rfl rfl
    rw [k] at t
    exact t

def argue (e p prior : Bool) (b : Basis Nat) (t : Moment) :=
  (file e p prior).canInvoke 7 ⟨101,101,5,t,b⟩ last last

theorem defence :
    argue e p prior .common start = .ok true ∧
    argue e p prior (.individual 1) ⟨50,1⟩ = BookInvoke.argue (.individual 6) 1 ∧
    argue e p prior (.individual 1) start = BookInvoke.argue (.individual 6) 2 ∧
    argue e p prior .unpaidForAssumption start = BookInvoke.argue .unpaidForAssumption 1 := by
  obtain ⟨s,h,_⟩ := witness e p prior
  rw [BookInvoke.distinction.1,BookInvoke.distinction.2.1,BookInvoke.distinction.2.2]
  refine ⟨BookInvoke.common _ _ _ _ _ h rfl start rfl,?_⟩
  unfold argue File.canInvoke
  rw [h]
  exact ⟨rfl,rfl,rfl⟩

theorem recovered (remaining unused : Nat) :
    debt e p - used e p mine q n = remaining ∧ q - used e p mine q n = unused ↔
    let taken := if !e && !p && mine && q > 0 && n > 0 then 1 else 0
    remaining + taken = debt e p ∧ unused + taken = q := by
  cases e <;> cases p <;> cases mine <;> simp [used,debt] <;>
    (try split) <;> omega

end Obligations.Audit.BookIncomingCuts
