import Audit.BookRiskCutsComplete
import Audit.BookDebtFormTests
import Audit.BookInvokeTests
namespace Obligations.Audit.BookIncomingCuts
open DebtAssumption BookPaperCuts BookRiskCuts
open BookAssetCuts (last)
open BookPriceCuts (debt)
open BookAssentCuts (Item)
open Surety (Moment)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option quotPrecheck false

def bring (law early pass : Bool) :=
  Source.fromAssignee (book law early pass) 101 (tick 3) last last

def carried (early pass : Bool) : Source Nat Nat Item :=
  {contract := 101,claim := {BookDateCuts.origin.claim with creditor := 5,quantity := 1},
   exercise := BookDateCuts.origin.exercise,time := tick 3,includeOpening := false,through := last,
   carried := ⟨101,900,tick (if early then 7 else 8),
      .external ⟨1,5,.money 7,if early then 1 else 0,.carried⟩⟩ ::
     (if pass then [⟨101,901,⟨50,3⟩,.external ⟨4,5,.money 7,if early then 0 else 1,.forwarded⟩⟩] else [])}

theorem handoff (law early pass : Bool) :
    bring law early pass = .ok (carried early pass) := by
  cases law <;> cases early <;> cases pass <;> rfl

def ref : Ref Nat Nat := ⟨101,101,94,1,5,1,7⟩
def agreement : Agreement Nat Nat :=
  ⟨ref,.debtors,⟨false,false,false⟩,.ordinary,some ⟨50,2⟩⟩
def assent (prior : Bool) :=
  if prior then BookIncoming.advance agreement (tick 10) last (tick 9) (some ⟨50,1⟩)
  else BookIncoming.direct agreement (tick 10) last (some ⟨50,1⟩)
def file (e p prior : Bool) : File Nat Nat Item :=
  {debt := carried e p,agreement,facts := assent prior}

def read (f : File Nat Nat Item) (t : Moment) :=
  (f.atTime t last).map fun pair =>
    (pair.1.account.remaining,pair.2.finding,pair.2.mode,pair.2.effective)

end Obligations.Audit.BookIncomingCuts
