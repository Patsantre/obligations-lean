import Audit.BookRiskCutsFile
namespace Obligations.Audit.BookRiskCuts
open ClaimTransfer ClaimTransfer.Bargain BookAssetCuts BookPaperCuts BookDateCuts BookPriceCuts
open BookAssentCuts (Item)
open Surety (Moment)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable (law early pass : Bool)

def check (l e p : Bool) (qty : Nat) :=
  ((seller l e p qty).review last last).map fun x => (x.phase,x.breaches.map Prod.fst)

theorem one :
    check law early pass 1 = .ok (.reviewed,[]) ∧
    check law early pass 2 = .ok (.reviewed,[.insufficient]) := by
  cases law <;> cases early <;> cases pass <;> constructor <;> rfl

theorem compare :
    (check law early pass 1).map (fun x => (x.1,x.2.length)) =
      (BookPointClaims.checkRight true 9000 20).map (fun x => (x.1,x.2.length)) ∧
    (check law early pass 2).map (fun x => (x.1,x.2.length)) =
      (BookPointClaims.checkRight true 10000 20).map (fun x => (x.1,x.2.length)) := by
  rw [(one law early pass).1,(one law early pass).2,BookPointClaims.insufficient.1,
    BookPointClaims.insufficient.2]
  exact ⟨rfl,rfl⟩

theorem guarantee (defect : Bool) :
    demand law early pass (if defect then 2 else 1) last =
      .ok (if debt early pass = 1 then some ⟨4,5,.perform 1⟩ else none) := by
  cases law <;> cases early <;> cases pass <;> cases defect <;> rfl

end Obligations.Audit.BookRiskCuts
