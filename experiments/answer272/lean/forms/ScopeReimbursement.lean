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

theorem routeP143 : Ledger.select 143 = P143 := by rfl
theorem scopeP143 : Certified (Ledger.select 143) axesP143 totalDomain 3 [2] := by
  rw [routeP143]
  exact certify P143 axesP143 totalDomain 3 [2] [1,42,0,42,0,0,0,0,0,7] rfl rfl rfl
#print axioms routeP143
#print axioms scopeP143

theorem domainP143 : LivesOn (Ledger.select 143) (regular axesP143 totalDomain) := by
  exact exact_area scopeP143 judgeP143 routeP143
#print axioms domainP143

theorem routeP144 : Ledger.select 144 = expanded144 := by rfl
theorem scopeP144 : Certified (Ledger.select 144) axesP144 totalDomain 3 [1] := by
  rw [routeP144]
  exact certify expanded144 axesP144 totalDomain 3 [1] [1,40,0,42,0,0,0,4] rfl rfl rfl
#print axioms routeP144
#print axioms scopeP144

theorem domainP144 : LivesOn (Ledger.select 144) scope144 := by
  exact life144 scopeP144
#print axioms domainP144

theorem routeP145 : Ledger.select 145 = P145 := by rfl
theorem scopeP145 : Certified (Ledger.select 145) axesP145 totalDomain 4 [3] := by
  rw [routeP145]
  exact certify P145 axesP145 totalDomain 4 [3] [1,17,0,17,0,0,40,0,0,0] rfl rfl rfl
#print axioms routeP145
#print axioms scopeP145

theorem domainP145 : LivesOn (Ledger.select 145) (regular axesP145 totalDomain) := by
  exact exact_area scopeP145 judgeP145 routeP145
#print axioms domainP145

theorem routeP146 : Ledger.select 146 = P146 := by rfl
theorem scopeP146 : Certified (Ledger.select 146) axesP146 totalDomain 4 [2] := by
  rw [routeP146]
  exact certify P146 axesP146 totalDomain 4 [2] [1,20,0,20,0,0,10,0,4,0] rfl rfl rfl
#print axioms routeP146
#print axioms scopeP146

theorem domainP146 : LivesOn (Ledger.select 146) (regular axesP146 totalDomain) := by
  exact exact_area scopeP146 judgeP146 routeP146
#print axioms domainP146

theorem routeP147 : Ledger.select 147 = P147 := by rfl
theorem scopeP147 : Certified (Ledger.select 147) axesP147 totalDomain 5 [4] := by
  rw [routeP147]
  exact certify P147 axesP147 totalDomain 5 [4] [1,20,0,22,0,0,399,20,0] rfl rfl rfl
#print axioms routeP147
#print axioms scopeP147

theorem domainP147 : LivesOn (Ledger.select 147) (regular axesP147 totalDomain) := by
  exact exact_area scopeP147 judgeP147 routeP147
#print axioms domainP147

theorem routeP148 : Ledger.select 148 = P148 := by rfl
theorem scopeP148 : Certified (Ledger.select 148) axesP148 totalDomain 4 [0] := by
  rw [routeP148]
  exact certify P148 axesP148 totalDomain 4 [0] [1,14,0,21,0,0,0,0] rfl rfl rfl
#print axioms routeP148
#print axioms scopeP148

theorem domainP148 : LivesOn (Ledger.select 148) (regular axesP148 totalDomain) := by
  exact exact_area scopeP148 judgeP148 routeP148
#print axioms domainP148

theorem routeP149 : Ledger.select 149 = P149 := by rfl
theorem scopeP149 : Certified (Ledger.select 149) axesP149 totalDomain 3 [2] := by
  rw [routeP149]
  exact certify P149 axesP149 totalDomain 3 [2] [1,21,0,21,0,0,0,0,0,0,2] rfl rfl rfl
#print axioms routeP149
#print axioms scopeP149

theorem domainP149 : LivesOn (Ledger.select 149) (regular axesP149 totalDomain) := by
  exact exact_area scopeP149 judgeP149 routeP149
#print axioms domainP149

theorem routeP150 : Ledger.select 150 = P150 := by rfl
theorem scopeP150 : Certified (Ledger.select 150) axesP150 totalDomain 5 [3] := by
  rw [routeP150]
  exact certify P150 axesP150 totalDomain 5 [3] [1,20,0,20,0,0,0,90,0] rfl rfl rfl
#print axioms routeP150
#print axioms scopeP150

theorem domainP150 : LivesOn (Ledger.select 150) (regular axesP150 totalDomain) := by
  exact exact_area scopeP150 judgeP150 routeP150
#print axioms domainP150

theorem routeP151 : Ledger.select 151 = P151 := by rfl
theorem scopeP151 : Certified (Ledger.select 151) axesP151 totalDomain 4 [3] := by
  rw [routeP151]
  exact certify P151 axesP151 totalDomain 4 [3] [1,20,0,20,0,0,0,0,60] rfl rfl rfl
#print axioms routeP151
#print axioms scopeP151

theorem domainP151 : LivesOn (Ledger.select 151) (regular axesP151 totalDomain) := by
  exact exact_area scopeP151 judgeP151 routeP151
#print axioms domainP151

theorem routeP152 : Ledger.select 152 = P152 := by rfl
theorem scopeP152 : Certified (Ledger.select 152) axesP152 totalDomain 3 [0] := by
  rw [routeP152]
  exact certify P152 axesP152 totalDomain 3 [0] [1,1,0,1,0,0,0,0] rfl rfl rfl
#print axioms routeP152
#print axioms scopeP152

theorem domainP152 : LivesOn (Ledger.select 152) (regular axesP152 totalDomain) := by
  exact exact_area scopeP152 judgeP152 routeP152
#print axioms domainP152

theorem routeP153 : Ledger.select 153 = P153 := by rfl
theorem scopeP153 : Certified (Ledger.select 153) axesP153 totalDomain 3 [0] := by
  rw [routeP153]
  exact certify P153 axesP153 totalDomain 3 [0] [1,1,0,1,0,0,1,0] rfl rfl rfl
#print axioms routeP153
#print axioms scopeP153

theorem domainP153 : LivesOn (Ledger.select 153) (regular axesP153 totalDomain) := by
  exact exact_area scopeP153 judgeP153 routeP153
#print axioms domainP153

theorem routeP154 : Ledger.select 154 = P154 := by rfl
theorem scopeP154 : Certified (Ledger.select 154) axesP154 totalDomain 3 [2] := by
  rw [routeP154]
  exact certify P154 axesP154 totalDomain 3 [2] [1,1,0,1,0,0,0,0,0] rfl rfl rfl
#print axioms routeP154
#print axioms scopeP154

theorem domainP154 : LivesOn (Ledger.select 154) (regular axesP154 totalDomain) := by
  exact exact_area scopeP154 judgeP154 routeP154
#print axioms domainP154

end Ledger.Audit
