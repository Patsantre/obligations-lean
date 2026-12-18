import Audit.BookPackageCutsFile
import Audit.AssumedActConsistency
namespace Obligations.Audit.BookPackageCuts
open BookPaperCuts BookIncomingCuts
open BookAssetCuts (last)
open BookPriceCuts (debt)
open BookAssentCuts (Item)
open Surety (Moment)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option quotPrecheck false

open DebtAssumption
def collateral (own kept : Bool) : SecurityFile Nat Nat :=
  {ref,id := 99,provider := if own then 1 else 10,asset := some 11,validFrom := tick 5,
   instrument := {securedId := 101,method := .pledge,effective := true,principalLimit := some 1},
   permissions := if !own && kept then [⟨99,ref,10,5,some [7],tick 9,tick 9,true⟩] else [],
   moves := if own && kept then [⟨ref,11,1,7,start,start⟩] else []}

def cover (own kept : Bool) :=
  (file false false false).securityAt (collateral own kept) last last
def side : SideDuty Nat Nat Nat :=
  ⟨101,101,103,⟨1,5,.perform 8⟩,⟨50,4⟩,none⟩

theorem additional (prior : Bool) :
    (file false false prior).incomingAct {ref} side last last = .ok (some ⟨7,5,.perform 8⟩) := by
  obtain ⟨s,h,_⟩ := witness false false prior
  exact AssumedActConsistency.act_result ⟨file false false prior,s,transferred,{ref},side⟩
    last last ⟨h,rfl,rfl,rfl,rfl,rfl⟩

variable (own kept : Bool)
theorem security :
    cover own kept = .ok ⟨if kept then .incoming else .ended,
      if own then (if kept then 7 else 1) else 10,if kept then 1 else 0⟩ := by
  cases own <;> cases kept <;> rfl

theorem priority (gross senior : Nat) :
    (file false false false).pledgeProceeds (collateral own kept) 11 ⟨gross,senior⟩ last last =
      .ok (if kept && senior < gross then 1 else 0) := by
  rw [BookPledged.recover _ _ _ _ _ _ _ (security own kept) rfl rfl]
  cases kept <;> simp <;> split <;> omega

theorem contrast :
    (cover false false).map Cover.status = (BookPledged.cover .release false).map Cover.status ∧
    (cover false true).map Cover.status = (BookPledged.cover .release true).map Cover.status ∧
    (cover true false).map Cover.status = (BookPledged.own false).map Cover.status ∧
    (cover true true).map Cover.status = (BookPledged.own true).map Cover.status := by
  rw [BookPledged.status.2.2.1,BookPledged.status.2.2.2,
    BookPledged.property.1,BookPledged.property.2,security,security,security,security]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookPackageCuts
