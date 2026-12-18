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

theorem routeP204 : Ledger.select 204 = P204 := by rfl
theorem scopeP204 : Certified (Ledger.select 204) axesP204 totalDomain 4 [2] := by
  rw [routeP204]
  exact certify P204 axesP204 totalDomain 4 [2] [1,20,0,30,0,0,19] rfl rfl rfl
#print axioms routeP204
#print axioms scopeP204

theorem domainP204 : LivesOn (Ledger.select 204) (regular axesP204 totalDomain) := by
  exact exact_area scopeP204 judgeP204 routeP204
#print axioms domainP204

theorem routeP205 : Ledger.select 205 = P205 := by rfl
theorem scopeP205 : Certified (Ledger.select 205) axesP205 totalDomain 5 [3] := by
  rw [routeP205]
  exact certify P205 axesP205 totalDomain 5 [3] [1,6,0,6,0,0,20,20,15,7] rfl rfl rfl
#print axioms routeP205
#print axioms scopeP205

theorem domainP205 : LivesOn (Ledger.select 205) (regular axesP205 totalDomain) := by
  exact exact_area scopeP205 judgeP205 routeP205
#print axioms domainP205

theorem routeP206 : Ledger.select 206 = P206 := by rfl
theorem scopeP206 : Certified (Ledger.select 206) axesP206 totalDomain 4 [3] := by
  rw [routeP206]
  exact certify P206 axesP206 totalDomain 4 [3] [1,6,0,7,0,0,0,1] rfl rfl rfl
#print axioms routeP206
#print axioms scopeP206

theorem domainP206 : LivesOn (Ledger.select 206) (regular axesP206 totalDomain) := by
  exact exact_area scopeP206 judgeP206 routeP206
#print axioms domainP206

theorem routeP207 : Ledger.select 207 = P207 := by rfl
theorem scopeP207 : Certified (Ledger.select 207) axesP207 totalDomain 3 [1] := by
  rw [routeP207]
  exact certify P207 axesP207 totalDomain 3 [1] [1,6,0,6,0,0,30,0,0,0] rfl rfl rfl
#print axioms routeP207
#print axioms scopeP207

theorem domainP207 : LivesOn (Ledger.select 207) (regular axesP207 totalDomain) := by
  exact exact_area scopeP207 judgeP207 routeP207
#print axioms domainP207

theorem routeP208 : Ledger.select 208 = P208 := by rfl
theorem scopeP208 : Certified (Ledger.select 208) axesP208 totalDomain 3 [1] := by
  rw [routeP208]
  exact certify P208 axesP208 totalDomain 3 [1] [1,6,0,8,0,0,0,0,0] rfl rfl rfl
#print axioms routeP208
#print axioms scopeP208

theorem domainP208 : LivesOn (Ledger.select 208) (regular axesP208 totalDomain) := by
  exact exact_area scopeP208 judgeP208 routeP208
#print axioms domainP208

theorem routeP209 : Ledger.select 209 = P209 := by rfl
theorem scopeP209 : Certified (Ledger.select 209) axesP209 knowledgeDomain 4 [0] := by
  rw [routeP209]
  exact certify P209 axesP209 knowledgeDomain 4 [0] [1,2,0,5,0,0,3,0,3] rfl rfl rfl
#print axioms routeP209
#print axioms scopeP209

theorem domainP209 : LivesOn (Ledger.select 209) (regular axesP209 knowledgeDomain) := by
  exact exact_area scopeP209 judgeP209 routeP209
#print axioms domainP209

theorem routeP210 : Ledger.select 210 = P210 := by rfl
theorem scopeP210 : Certified (Ledger.select 210) axesP210 totalDomain 3 [2] := by
  rw [routeP210]
  exact certify P210 axesP210 totalDomain 3 [2] [1,23,0,30,0,0,0,600,1300,0] rfl rfl rfl
#print axioms routeP210
#print axioms scopeP210

theorem domainP210 : LivesOn (Ledger.select 210) (regular axesP210 totalDomain) := by
  exact exact_area scopeP210 judgeP210 routeP210
#print axioms domainP210

theorem routeP211 : Ledger.select 211 = P211 := by rfl
theorem scopeP211 : Certified (Ledger.select 211) axesP211 totalDomain 4 [3] := by
  rw [routeP211]
  exact certify P211 axesP211 totalDomain 4 [3] [1,26,0,26,0,0,89,89,110] rfl rfl rfl
#print axioms routeP211
#print axioms scopeP211

theorem domainP211 : LivesOn (Ledger.select 211) (regular axesP211 totalDomain) := by
  exact exact_area scopeP211 judgeP211 routeP211
#print axioms domainP211

theorem routeP212 : Ledger.select 212 = P212 := by rfl
theorem scopeP212 : Certified (Ledger.select 212) axesP212 totalDomain 3 [1] := by
  rw [routeP212]
  exact certify P212 axesP212 totalDomain 3 [1] [1,26,0,30,0,0,1,1000,0] rfl rfl rfl
#print axioms routeP212
#print axioms scopeP212

theorem domainP212 : LivesOn (Ledger.select 212) (regular axesP212 totalDomain) := by
  exact exact_area scopeP212 judgeP212 routeP212
#print axioms domainP212

theorem routeP213 : Ledger.select 213 = P213 := by rfl
theorem scopeP213 : Certified (Ledger.select 213) axesP213 totalDomain 5 [3] := by
  rw [routeP213]
  exact certify P213 axesP213 totalDomain 5 [3] [1,6,0,6,0,0,40,0,0] rfl rfl rfl
#print axioms routeP213
#print axioms scopeP213

theorem domainP213 : LivesOn (Ledger.select 213) (regular axesP213 totalDomain) := by
  exact exact_area scopeP213 judgeP213 routeP213
#print axioms domainP213

theorem routeP214 : Ledger.select 214 = P214 := by rfl
theorem scopeP214 : Certified (Ledger.select 214) axesP214 totalDomain 3 [2] := by
  rw [routeP214]
  exact certify P214 axesP214 totalDomain 3 [2] [1,6,0,6,0,0,30,10,0,0,0] rfl rfl rfl
#print axioms routeP214
#print axioms scopeP214

theorem domainP214 : LivesOn (Ledger.select 214) (broad axesP214 8 (fun _ => true) totalDomain) := by
  apply interval_area scopeP214 _ _ judgeP214 routeP214
  intro c t k l m xs h
  have sz := range_length _ _ _ _ h
  obtain ⟨y0,y1,y2,y3,y4,rfl⟩ := tuple5 xs (by simpa [axesP214] using sz)
  exact iff_of_true rfl rfl
#print axioms domainP214

theorem routeP215 : Ledger.select 215 = P215 := by rfl
theorem scopeP215 : Certified (Ledger.select 215) axesP215 totalDomain 4 [1] := by
  rw [routeP215]
  exact certify P215 axesP215 totalDomain 4 [1] [1,4,0,4,0,0,0,0,10] rfl rfl rfl
#print axioms routeP215
#print axioms scopeP215

theorem domainP215 : LivesOn (Ledger.select 215) (regular axesP215 totalDomain) := by
  exact exact_area scopeP215 judgeP215 routeP215
#print axioms domainP215

theorem routeP216 : Ledger.select 216 = P216 := by rfl
theorem scopeP216 : Certified (Ledger.select 216) axesP216 totalDomain 3 [1] := by
  rw [routeP216]
  exact certify P216 axesP216 totalDomain 3 [1] [1,4,0,4,0,0,0,0] rfl rfl rfl
#print axioms routeP216
#print axioms scopeP216

theorem domainP216 : LivesOn (Ledger.select 216) (regular axesP216 totalDomain) := by
  exact exact_area scopeP216 judgeP216 routeP216
#print axioms domainP216

end Ledger.Audit
