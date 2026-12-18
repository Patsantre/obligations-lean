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

theorem routeP191 : Ledger.select 191 = P191 := by rfl
theorem scopeP191 : Certified (Ledger.select 191) axesP191 damagesDomain 3 [2] := by
  rw [routeP191]
  exact certify P191 axesP191 damagesDomain 3 [2] [1,21,0,22,0,0,40,50,0,0] rfl rfl rfl
#print axioms routeP191
#print axioms scopeP191

theorem domainP191 : LivesOn (Ledger.select 191) (regular axesP191 damagesDomain) := by
  exact exact_area scopeP191 judgeP191 routeP191
#print axioms domainP191

theorem routeP192 : Ledger.select 192 = P192 := by rfl
theorem scopeP192 : Certified (Ledger.select 192) axesP192 totalDomain 4 [2] := by
  rw [routeP192]
  exact certify P192 axesP192 totalDomain 4 [2] [1,12,0,12,0,0,0,11,0,200] rfl rfl rfl
#print axioms routeP192
#print axioms scopeP192

theorem domainP192 : LivesOn (Ledger.select 192) (regular axesP192 totalDomain) := by
  exact exact_area scopeP192 judgeP192 routeP192
#print axioms domainP192

theorem routeP193 : Ledger.select 193 = P193 := by rfl
theorem scopeP193 : Certified (Ledger.select 193) axesP193 totalDomain 5 [4] := by
  rw [routeP193]
  exact certify P193 axesP193 totalDomain 5 [4] [1,1,0,10,0,0,4,3] rfl rfl rfl
#print axioms routeP193
#print axioms scopeP193

theorem domainP193 : LivesOn (Ledger.select 193) (regular axesP193 totalDomain) := by
  exact exact_area scopeP193 judgeP193 routeP193
#print axioms domainP193

theorem routeP194 : Ledger.select 194 = P194 := by rfl
theorem scopeP194 : Certified (Ledger.select 194) axesP194 totalDomain 3 [1] := by
  rw [routeP194]
  exact certify P194 axesP194 totalDomain 3 [1] [1,3,0,10,0,0,4,4] rfl rfl rfl
#print axioms routeP194
#print axioms scopeP194

theorem domainP194 : LivesOn (Ledger.select 194) (regular axesP194 totalDomain) := by
  exact exact_area scopeP194 judgeP194 routeP194
#print axioms domainP194

theorem routeP195 : Ledger.select 195 = P195 := by rfl
theorem scopeP195 : Certified (Ledger.select 195) axesP195 totalDomain 4 [2] := by
  rw [routeP195]
  exact certify P195 axesP195 totalDomain 4 [2] [1,1,0,10,0,0,0,0] rfl rfl rfl
#print axioms routeP195
#print axioms scopeP195

theorem domainP195 : LivesOn (Ledger.select 195) (regular axesP195 totalDomain) := by
  exact exact_area scopeP195 judgeP195 routeP195
#print axioms domainP195

theorem routeP196 : Ledger.select 196 = P196 := by rfl
theorem scopeP196 : Certified (Ledger.select 196) axesP196 totalDomain 2 [1] := by
  rw [routeP196]
  exact certify P196 axesP196 totalDomain 2 [1] [1,9,0,9,0,0,0,0,0,0,0] rfl rfl rfl
#print axioms routeP196
#print axioms scopeP196

theorem domainP196 : LivesOn (Ledger.select 196) (regular axesP196 totalDomain) := by
  exact exact_area scopeP196 judgeP196 routeP196
#print axioms domainP196

theorem routeP197 : Ledger.select 197 = P197 := by rfl
theorem scopeP197 : Certified (Ledger.select 197) axesP197 totalDomain 3 [1] := by
  rw [routeP197]
  exact certify P197 axesP197 totalDomain 3 [1] [1,4,0,4,0,0,0,1,6] rfl rfl rfl
#print axioms routeP197
#print axioms scopeP197

theorem domainP197 : LivesOn (Ledger.select 197) (regular axesP197 totalDomain) := by
  exact exact_area scopeP197 judgeP197 routeP197
#print axioms domainP197

theorem routeP198 : Ledger.select 198 = P198 := by rfl
theorem scopeP198 : Certified (Ledger.select 198) axesP198 totalDomain 4 [1] := by
  rw [routeP198]
  exact certify P198 axesP198 totalDomain 4 [1] [1,2,0,5,0,0,81,0] rfl rfl rfl
#print axioms routeP198
#print axioms scopeP198

theorem domainP198 : LivesOn (Ledger.select 198) (regular axesP198 totalDomain) := by
  exact exact_area scopeP198 judgeP198 routeP198
#print axioms domainP198

theorem routeP199 : Ledger.select 199 = P199 := by rfl
theorem scopeP199 : Certified (Ledger.select 199) axesP199 totalDomain 4 [3] := by
  rw [routeP199]
  exact certify P199 axesP199 totalDomain 4 [3] [1,4,0,4,0,0,0,0,90,30] rfl rfl rfl
#print axioms routeP199
#print axioms scopeP199

theorem domainP199 : LivesOn (Ledger.select 199) (regular axesP199 totalDomain) := by
  exact exact_area scopeP199 judgeP199 routeP199
#print axioms domainP199

theorem routeP200 : Ledger.select 200 = P200 := by rfl
theorem scopeP200 : Certified (Ledger.select 200) axesP200 totalDomain 3 [2] := by
  rw [routeP200]
  exact certify P200 axesP200 totalDomain 3 [2] [1,4,0,4,0,0,11,1] rfl rfl rfl
#print axioms routeP200
#print axioms scopeP200

theorem domainP200 : LivesOn (Ledger.select 200) (regular axesP200 totalDomain) := by
  exact exact_area scopeP200 judgeP200 routeP200
#print axioms domainP200

theorem routeP201 : Ledger.select 201 = P201 := by rfl
theorem scopeP201 : Certified (Ledger.select 201) axesP201 estateDomain 4 [2] := by
  rw [routeP201]
  exact certify P201 axesP201 estateDomain 4 [2] [1,5,0,10,0,0,70,10,10] rfl rfl rfl
#print axioms routeP201
#print axioms scopeP201

theorem domainP201 : LivesOn (Ledger.select 201) (broad axesP201 6 (fun _ => true) estateDomain) := by
  apply interval_area scopeP201 _ _ judgeP201 routeP201
  exact assets
#print axioms domainP201

theorem routeP202 : Ledger.select 202 = P202 := by rfl
theorem scopeP202 : Certified (Ledger.select 202) axesP202 totalDomain 4 [0] := by
  rw [routeP202]
  exact certify P202 axesP202 totalDomain 4 [0] [1,1,0,10,0,0,0,0] rfl rfl rfl
#print axioms routeP202
#print axioms scopeP202

theorem domainP202 : LivesOn (Ledger.select 202) (regular axesP202 totalDomain) := by
  exact exact_area scopeP202 judgeP202 routeP202
#print axioms domainP202

theorem routeP203 : Ledger.select 203 = P203 := by rfl
theorem scopeP203 : Certified (Ledger.select 203) axesP203 totalDomain 7 [0] := by
  rw [routeP203]
  exact certify P203 axesP203 totalDomain 7 [0] [1,8,0,20,0,0,0,0] rfl rfl rfl
#print axioms routeP203
#print axioms scopeP203

theorem domainP203 : LivesOn (Ledger.select 203) (regular axesP203 totalDomain) := by
  exact exact_area scopeP203 judgeP203 routeP203
#print axioms domainP203

end Ledger.Audit
