import Catalog
import Boundaries
import Exchanges
import Nested
import OuterProof
namespace Ledger.Audit
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 80000000
set_option linter.unusedVariables false

theorem routeP112 : Ledger.select 112 = P112 := by rfl
theorem scopeP112 : Certified (Ledger.select 112) axesP112 totalDomain 6 [3] := by
  rw [routeP112]
  exact certify P112 axesP112 totalDomain 6 [3] [1,3,0,3,0,0,0,0,0] rfl rfl rfl
#print axioms routeP112
#print axioms scopeP112

theorem domainP112 : LivesOn (Ledger.select 112) (broad axesP112 6 (fun x => between 0 x 290) totalDomain) := by
  apply interval_area scopeP112 _ _ judgeP112 routeP112
  intro c t k l m xs h
  have sz := range_length _ _ _ _ h
  obtain ⟨y0,y1,y2,rfl⟩ := tuple3 xs (by simpa [axesP112] using sz)
  exact iff_of_true rfl rfl
#print axioms domainP112

theorem routeP113 : Ledger.select 113 = P113 := by rfl
theorem scopeP113 : Certified (Ledger.select 113) axesP113 totalDomain 3 [1] := by
  rw [routeP113]
  exact certify P113 axesP113 totalDomain 3 [1] [1,8,0,8,0,0,500,5,500,0] rfl rfl rfl
#print axioms routeP113
#print axioms scopeP113

theorem domainP113 : LivesOn (Ledger.select 113) (regular axesP113 totalDomain) := by
  exact exact_area scopeP113 judgeP113 routeP113
#print axioms domainP113

theorem routeP114 : Ledger.select 114 = P114 := by rfl
theorem scopeP114 : Certified (Ledger.select 114) axesP114 totalDomain 3 [1] := by
  rw [routeP114]
  exact certify P114 axesP114 totalDomain 3 [1] [1,3,0,6,0,0,80,5,4] rfl rfl rfl
#print axioms routeP114
#print axioms scopeP114

theorem domainP114 : LivesOn (Ledger.select 114) (regular axesP114 totalDomain) := by
  exact exact_area scopeP114 judgeP114 routeP114
#print axioms domainP114

theorem routeP115 : Ledger.select 115 = P115 := by rfl
theorem scopeP115 : Certified (Ledger.select 115) axesP115 totalDomain 3 [0] := by
  rw [routeP115]
  exact certify P115 axesP115 totalDomain 3 [0] [1,2,0,8,0,0,2,6,0] rfl rfl rfl
#print axioms routeP115
#print axioms scopeP115

theorem domainP115 : LivesOn (Ledger.select 115) (regular axesP115 totalDomain) := by
  exact exact_area scopeP115 judgeP115 routeP115
#print axioms domainP115

theorem routeP116 : Ledger.select 116 = P116 := by rfl
theorem scopeP116 : Certified (Ledger.select 116) axesP116 totalDomain 4 [2] := by
  rw [routeP116]
  exact certify P116 axesP116 totalDomain 4 [2] [1,2,0,7,0,0,1,0,0] rfl rfl rfl
#print axioms routeP116
#print axioms scopeP116

theorem domainP116 : LivesOn (Ledger.select 116) (regular axesP116 totalDomain) := by
  exact exact_area scopeP116 judgeP116 routeP116
#print axioms domainP116

theorem routeP117 : Ledger.select 117 = P117 := by rfl
theorem scopeP117 : Certified (Ledger.select 117) axesP117 totalDomain 3 [0] := by
  rw [routeP117]
  exact certify P117 axesP117 totalDomain 3 [0] [1,4,0,9,0,0,1,2,69,7] rfl rfl rfl
#print axioms routeP117
#print axioms scopeP117

theorem domainP117 : LivesOn (Ledger.select 117) (regular axesP117 totalDomain) := by
  exact exact_area scopeP117 judgeP117 routeP117
#print axioms domainP117

theorem routeP118 : Ledger.select 118 = P118 := by rfl
theorem scopeP118 : Certified (Ledger.select 118) axesP118 totalDomain 3 [0] := by
  rw [routeP118]
  exact certify P118 axesP118 totalDomain 3 [0] [1,740,0,740,0,0,0,0,424,0] rfl rfl rfl
#print axioms routeP118
#print axioms scopeP118

theorem domainP118 : LivesOn (Ledger.select 118) (regular axesP118 totalDomain) := by
  exact exact_area scopeP118 judgeP118 routeP118
#print axioms domainP118

theorem routeP119 : Ledger.select 119 = P119 := by rfl
theorem scopeP119 : Certified (Ledger.select 119) axesP119 totalDomain 3 [1] := by
  rw [routeP119]
  exact certify P119 axesP119 totalDomain 3 [1] [1,15,0,16,0,0,80,0,20] rfl rfl rfl
#print axioms routeP119
#print axioms scopeP119

theorem domainP119 : LivesOn (Ledger.select 119) (regular axesP119 totalDomain) := by
  exact exact_area scopeP119 judgeP119 routeP119
#print axioms domainP119

theorem routeP120 : Ledger.select 120 = P120 := by rfl
theorem scopeP120 : Certified (Ledger.select 120) axesP120 totalDomain 2 [1] := by
  rw [routeP120]
  exact certify P120 axesP120 totalDomain 2 [1] [1,16,0,16,0,0,0,0,0] rfl rfl rfl
#print axioms routeP120
#print axioms scopeP120

theorem domainP120 : LivesOn (Ledger.select 120) (regular axesP120 totalDomain) := by
  exact exact_area scopeP120 judgeP120 routeP120
#print axioms domainP120

theorem routeP121 : Ledger.select 121 = P121 := by rfl
theorem scopeP121 : Certified (Ledger.select 121) axesP121 totalDomain 3 [0] := by
  rw [routeP121]
  exact certify P121 axesP121 totalDomain 3 [0] [1,14,0,14,0,0,0,0,0,0] rfl rfl rfl
#print axioms routeP121
#print axioms scopeP121

theorem domainP121 : LivesOn (Ledger.select 121) (regular axesP121 totalDomain) := by
  exact exact_area scopeP121 judgeP121 routeP121
#print axioms domainP121

end Ledger.Audit
