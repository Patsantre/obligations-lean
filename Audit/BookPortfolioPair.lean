import Audit.BookPortfolioCase
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology Consistency BookSuretyPayment Portfolio
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def accountMinor : Collection String String partialSale :=
  ((titleFile limited partialSale provedIV endDate caseIV).atTime caseIV.received).toOption.get (by rfl)

theorem basicMinor : TitleOK limited partialSale provedIV endDate caseIV accountMinor := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,(by intro t h; cases h),by decide,by decide,rfl,rfl,rfl,by decide,?_,by rfl,?_⟩
  · refine ⟨rfl,rfl,rfl,by decide,by decide,by decide,rfl,?_,_,_,by rfl,by rfl,by rfl⟩
    intro e mem
    cases mem
  apply AssignmentRiskConsistency.admissible_of_result _ _ _ _ (by rfl)

theorem registeredMinor : TitleOK limited partialSale provedIV endDate enteredIV accountMinor := by
  refine {basicMinor with registration := ?_}
  refine ⟨rfl,rfl,rfl,by decide,by decide,by decide,rfl,?_,_,_,by rfl,by rfl,by rfl⟩
  intro e mem _
  change e ∈ [registerIV] at mem
  simp at mem
  subst e
  rfl

theorem resaleMinor : ResaleOK limited partialSale provedIV 5 endDate :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by intro t h; cases h⟩


def accountMajor : Collection String String majorSale :=
  ((titleFile limited majorSale provedIV endDate caseIV).atTime caseIV.received).toOption.get (by rfl)

theorem basicMajor : TitleOK limited majorSale provedIV endDate caseIV accountMajor := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,(by intro t h; cases h),by decide,by decide,rfl,rfl,rfl,by decide,?_,by rfl,?_⟩
  · refine ⟨rfl,rfl,rfl,by decide,by decide,by decide,rfl,?_,_,_,by rfl,by rfl,by rfl⟩
    intro e mem
    cases mem
  apply AssignmentRiskConsistency.admissible_of_result _ _ _ _ (by rfl)

theorem registeredMajor : TitleOK limited majorSale provedIV endDate enteredIV accountMajor := by
  refine {basicMajor with registration := ?_}
  refine ⟨rfl,rfl,rfl,by decide,by decide,by decide,rfl,?_,_,_,by rfl,by rfl,by rfl⟩
  intro e mem _
  change e ∈ [registerIV] at mem
  simp at mem
  subst e
  rfl

theorem resaleMajor : ResaleOK limited majorSale provedIV 5 endDate :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by intro t h; cases h⟩


theorem laterSale : Realized limited (ctx policy) ⟨none,.prohibited⟩ cappedOut endDate 9 300 both 700 5 majorSale :=
  ⟨by rfl,by decide,by decide,by decide,by rfl,by rfl,by rfl,by rfl⟩

noncomputable def pairPlan : Bool → SectionPlan (Lawsuits String String) sarbash
  | false => portfolioCase true true true true .deathFirst 0 100 8 500 300 partialSale accountMinor
      minor resaleMinor registeredMinor (by rfl) (by decide)
  | true => portfolioCase false false false false .liquidationFirst 30 200 9 300 700 majorSale accountMajor
      laterSale resaleMajor registeredMajor (by rfl) (by decide)

end Obligations.Audit.BookFill.ChargeTests
