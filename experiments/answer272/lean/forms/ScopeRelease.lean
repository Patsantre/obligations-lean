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

theorem routeP262 : Ledger.select 262 = P262 := by rfl
theorem scopeP262 : Certified (Ledger.select 262) axesP262 totalDomain 4 [1] := by
  rw [routeP262]
  exact certify P262 axesP262 totalDomain 4 [1] [1,10,0,40,0,0,0,0,8,0,20000] rfl rfl rfl
#print axioms routeP262
#print axioms scopeP262

theorem domainP262 : LivesOn (Ledger.select 262) (broad axesP262 10 (fun x => between 0 x 50000) totalDomain) := by
  apply interval_area scopeP262 _ _ judgeP262 routeP262
  intro c t k l m xs h
  have sz := range_length _ _ _ _ h
  obtain ⟨y0,y1,y2,y3,y4,rfl⟩ := tuple5 xs (by simpa [axesP262] using sz)
  exact iff_of_true rfl rfl
#print axioms domainP262

theorem routeP263 : Ledger.select 263 = P263 := by rfl
theorem scopeP263 : Certified (Ledger.select 263) axesP263 totalDomain 5 [2] := by
  rw [routeP263]
  exact certify P263 axesP263 totalDomain 5 [2] [1,20,0,20,0,0,0,0] rfl rfl rfl
#print axioms routeP263
#print axioms scopeP263

theorem domainP263 : LivesOn (Ledger.select 263) (regular axesP263 totalDomain) := by
  exact exact_area scopeP263 judgeP263 routeP263
#print axioms domainP263

theorem routeP264 : Ledger.select 264 = P264 := by rfl
theorem scopeP264 : Certified (Ledger.select 264) axesP264 totalDomain 7 [5] := by
  rw [routeP264]
  exact certify P264 axesP264 totalDomain 7 [5] [1,10,0,12,0,0,0,0] rfl rfl rfl
#print axioms routeP264
#print axioms scopeP264

theorem domainP264 : LivesOn (Ledger.select 264) (regular axesP264 totalDomain) := by
  exact exact_area scopeP264 judgeP264 routeP264
#print axioms domainP264

theorem routeP265 : Ledger.select 265 = P265 := by rfl
theorem scopeP265 : Certified (Ledger.select 265) axesP265 totalDomain 3 [2] := by
  rw [routeP265]
  exact certify P265 axesP265 totalDomain 3 [2] [1,1,0,1,0,0,0,0,0] rfl rfl rfl
#print axioms routeP265
#print axioms scopeP265

theorem domainP265 : LivesOn (Ledger.select 265) (regular axesP265 totalDomain) := by
  exact exact_area scopeP265 judgeP265 routeP265
#print axioms domainP265

theorem routeP266 : Ledger.select 266 = P266 := by rfl
theorem scopeP266 : Certified (Ledger.select 266) axesP266 totalDomain 6 [4] := by
  rw [routeP266]
  exact certify P266 axesP266 totalDomain 6 [4] [1,20,0,30,0,0,0,0,0,0] rfl rfl rfl
#print axioms routeP266
#print axioms scopeP266

theorem domainP266 : LivesOn (Ledger.select 266) (regular axesP266 totalDomain) := by
  exact exact_area scopeP266 judgeP266 routeP266
#print axioms domainP266

theorem routeP267 : Ledger.select 267 = P267 := by rfl
theorem scopeP267 : Certified (Ledger.select 267) axesP267 totalDomain 3 [1] := by
  rw [routeP267]
  exact certify P267 axesP267 totalDomain 3 [1] [1,9,0,30,0,0,0,0,0] rfl rfl rfl
#print axioms routeP267
#print axioms scopeP267

theorem domainP267 : LivesOn (Ledger.select 267) (regular axesP267 totalDomain) := by
  exact exact_area scopeP267 judgeP267 routeP267
#print axioms domainP267

theorem routeP268 : Ledger.select 268 = P268 := by rfl
theorem scopeP268 : Certified (Ledger.select 268) axesP268 totalDomain 4 [2] := by
  rw [routeP268]
  exact certify P268 axesP268 totalDomain 4 [2] [1,12,0,13,0,0,0] rfl rfl rfl
#print axioms routeP268
#print axioms scopeP268

theorem domainP268 : LivesOn (Ledger.select 268) (regular axesP268 totalDomain) := by
  exact exact_area scopeP268 judgeP268 routeP268
#print axioms domainP268

theorem routeP269 : Ledger.select 269 = P269 := by rfl
theorem scopeP269 : Certified (Ledger.select 269) axesP269 totalDomain 3 [1] := by
  rw [routeP269]
  exact certify P269 axesP269 totalDomain 3 [1] [1,14,0,30,0,0,0,0,0] rfl rfl rfl
#print axioms routeP269
#print axioms scopeP269

theorem domainP269 : LivesOn (Ledger.select 269) (regular axesP269 totalDomain) := by
  exact exact_area scopeP269 judgeP269 routeP269
#print axioms domainP269

theorem routeP270 : Ledger.select 270 = P270 := by rfl
theorem scopeP270 : Certified (Ledger.select 270) axesP270 totalDomain 4 [3] := by
  rw [routeP270]
  exact certify P270 axesP270 totalDomain 4 [3] [1,11,0,13,0,0,0,0] rfl rfl rfl
#print axioms routeP270
#print axioms scopeP270

theorem domainP270 : LivesOn (Ledger.select 270) (regular axesP270 totalDomain) := by
  exact exact_area scopeP270 judgeP270 routeP270
#print axioms domainP270

theorem routeP271 : Ledger.select 271 = P271 := by rfl
theorem scopeP271 : Certified (Ledger.select 271) axesP271 totalDomain 5 [3] := by
  rw [routeP271]
  exact certify P271 axesP271 totalDomain 5 [3] [1,12,0,14,0,0,0,0,0] rfl rfl rfl
#print axioms routeP271
#print axioms scopeP271

theorem domainP271 : LivesOn (Ledger.select 271) (regular axesP271 totalDomain) := by
  exact exact_area scopeP271 judgeP271 routeP271
#print axioms domainP271

theorem routeP272 : Ledger.select 272 = P272 := by rfl
theorem scopeP272 : Certified (Ledger.select 272) axesP272 totalDomain 3 [1] := by
  rw [routeP272]
  exact certify P272 axesP272 totalDomain 3 [1] [1,12,0,13,0,0,0,0,0,0] rfl rfl rfl
#print axioms routeP272
#print axioms scopeP272

theorem domainP272 : LivesOn (Ledger.select 272) (regular axesP272 totalDomain) := by
  exact exact_area scopeP272 judgeP272 routeP272
#print axioms domainP272

end Ledger.Audit
