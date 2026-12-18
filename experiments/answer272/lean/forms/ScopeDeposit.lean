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

theorem routeP155 : Ledger.select 155 = P155 := by rfl
theorem scopeP155 : Certified (Ledger.select 155) axesP155 totalDomain 3 [2] := by
  rw [routeP155]
  exact certify P155 axesP155 totalDomain 3 [2] [1,1,0,1,0,0,0,0,0] rfl rfl rfl
#print axioms routeP155
#print axioms scopeP155

theorem domainP155 : LivesOn (Ledger.select 155) (regular axesP155 totalDomain) := by
  exact exact_area scopeP155 judgeP155 routeP155
#print axioms domainP155

theorem routeP156 : Ledger.select 156 = P156 := by rfl
theorem scopeP156 : Certified (Ledger.select 156) axesP156 totalDomain 5 [1] := by
  rw [routeP156]
  exact certify P156 axesP156 totalDomain 5 [1] [1,3,0,3,0,0,0,0] rfl rfl rfl
#print axioms routeP156
#print axioms scopeP156

theorem domainP156 : LivesOn (Ledger.select 156) (regular axesP156 totalDomain) := by
  exact exact_area scopeP156 judgeP156 routeP156
#print axioms domainP156

theorem routeP157 : Ledger.select 157 = P157 := by rfl
theorem scopeP157 : Certified (Ledger.select 157) axesP157 totalDomain 6 [5] := by
  rw [routeP157]
  exact certify P157 axesP157 totalDomain 6 [5] [1,3,0,3,0,0,0,20,0] rfl rfl rfl
#print axioms routeP157
#print axioms scopeP157

theorem domainP157 : LivesOn (Ledger.select 157) (regular axesP157 totalDomain) := by
  exact exact_area scopeP157 judgeP157 routeP157
#print axioms domainP157

theorem routeP158 : Ledger.select 158 = P158 := by rfl
theorem scopeP158 : Certified (Ledger.select 158) axesP158 totalDomain 4 [2] := by
  rw [routeP158]
  exact certify P158 axesP158 totalDomain 4 [2] [1,2,0,4,0,0,1,2,5] rfl rfl rfl
#print axioms routeP158
#print axioms scopeP158

theorem domainP158 : LivesOn (Ledger.select 158) (regular axesP158 totalDomain) := by
  exact exact_area scopeP158 judgeP158 routeP158
#print axioms domainP158

theorem routeP159 : Ledger.select 159 = expanded159 := by rfl
theorem scopeP159 : Certified (Ledger.select 159) axesP159 totalDomain 5 [1] := by
  rw [routeP159]
  exact certify expanded159 axesP159 totalDomain 5 [1] [1,3,0,5,0,0,5,0] rfl rfl rfl
#print axioms routeP159
#print axioms scopeP159

theorem domainP159 : LivesOn (Ledger.select 159) scope159 := by
  exact life159 scopeP159
#print axioms domainP159

theorem routeP160 : Ledger.select 160 = P160 := by rfl
theorem scopeP160 : Certified (Ledger.select 160) axesP160 totalDomain 7 [6] := by
  rw [routeP160]
  exact certify P160 axesP160 totalDomain 7 [6] [1,3,0,3,0,0,0,0] rfl rfl rfl
#print axioms routeP160
#print axioms scopeP160

theorem domainP160 : LivesOn (Ledger.select 160) (regular axesP160 totalDomain) := by
  exact exact_area scopeP160 judgeP160 routeP160
#print axioms domainP160

theorem routeP161 : Ledger.select 161 = P161 := by rfl
theorem scopeP161 : Certified (Ledger.select 161) axesP161 totalDomain 4 [2] := by
  rw [routeP161]
  exact certify P161 axesP161 totalDomain 4 [2] [1,1,0,3,0,0,0,0] rfl rfl rfl
#print axioms routeP161
#print axioms scopeP161

theorem domainP161 : LivesOn (Ledger.select 161) (regular axesP161 totalDomain) := by
  exact exact_area scopeP161 judgeP161 routeP161
#print axioms domainP161

theorem routeP162 : Ledger.select 162 = P162 := by rfl
theorem scopeP162 : Certified (Ledger.select 162) axesP162 totalDomain 4 [3] := by
  rw [routeP162]
  exact certify P162 axesP162 totalDomain 4 [3] [1,4,0,4,0,0,1,1,1,0] rfl rfl rfl
#print axioms routeP162
#print axioms scopeP162

theorem domainP162 : LivesOn (Ledger.select 162) (regular axesP162 totalDomain) := by
  exact exact_area scopeP162 judgeP162 routeP162
#print axioms domainP162

end Ledger.Audit
