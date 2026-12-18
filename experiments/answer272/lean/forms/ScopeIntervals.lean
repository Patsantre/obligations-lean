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

theorem routeP241 : Ledger.select 241 = P241 := by rfl
theorem scopeP241 : Certified (Ledger.select 241) axesP241 totalDomain 3 [0] := by
  rw [routeP241]
  exact certify P241 axesP241 totalDomain 3 [0] [1,8,0,10,0,0,2,4,2] rfl rfl rfl
#print axioms routeP241
#print axioms scopeP241

theorem domainP241 : LivesOn (Ledger.select 241) (regular axesP241 totalDomain) := by
  exact exact_area scopeP241 judgeP241 routeP241
#print axioms domainP241

theorem routeP242 : Ledger.select 242 = P242 := by rfl
theorem scopeP242 : Certified (Ledger.select 242) axesP242 totalDomain 3 [1] := by
  rw [routeP242]
  exact certify P242 axesP242 totalDomain 3 [1] [1,8,0,10,0,0,1,0,2] rfl rfl rfl
#print axioms routeP242
#print axioms scopeP242

theorem domainP242 : LivesOn (Ledger.select 242) (regular axesP242 totalDomain) := by
  exact exact_area scopeP242 judgeP242 routeP242
#print axioms domainP242

theorem routeP243 : Ledger.select 243 = P243 := by rfl
theorem scopeP243 : Certified (Ledger.select 243) axesP243 intervalDomain 3 [2] := by
  rw [routeP243]
  exact certify P243 axesP243 intervalDomain 3 [2] [1,12,0,20,0,0,6,7,7] rfl rfl rfl
#print axioms routeP243
#print axioms scopeP243

theorem domainP243 : LivesOn (Ledger.select 243) (regular axesP243 intervalDomain) := by
  exact exact_area scopeP243 judgeP243 routeP243
#print axioms domainP243

theorem routeP244 : Ledger.select 244 = P244 := by rfl
theorem scopeP244 : Certified (Ledger.select 244) axesP244 totalDomain 4 [1] := by
  rw [routeP244]
  exact certify P244 axesP244 totalDomain 4 [1] [1,8,0,10,0,0,3,0,2] rfl rfl rfl
#print axioms routeP244
#print axioms scopeP244

theorem domainP244 : LivesOn (Ledger.select 244) (regular axesP244 totalDomain) := by
  exact exact_area scopeP244 judgeP244 routeP244
#print axioms domainP244

theorem routeP245 : Ledger.select 245 = P245 := by rfl
theorem scopeP245 : Certified (Ledger.select 245) axesP245 totalDomain 3 [0] := by
  rw [routeP245]
  exact certify P245 axesP245 totalDomain 3 [0] [1,3,0,10,0,0,1,2,0] rfl rfl rfl
#print axioms routeP245
#print axioms scopeP245

theorem domainP245 : LivesOn (Ledger.select 245) (regular axesP245 totalDomain) := by
  exact exact_area scopeP245 judgeP245 routeP245
#print axioms domainP245

theorem routeP246 : Ledger.select 246 = P246 := by rfl
theorem scopeP246 : Certified (Ledger.select 246) axesP246 totalDomain 2 [1] := by
  rw [routeP246]
  exact certify P246 axesP246 totalDomain 2 [1] [1,15,0,20,0,0,0,40,40,0] rfl rfl rfl
#print axioms routeP246
#print axioms scopeP246

theorem domainP246 : LivesOn (Ledger.select 246) (broad axesP246 7 (atMost 1) totalDomain) := by
  apply interval_area scopeP246 _ _ judgeP246 routeP246
  intro c t k l m xs h
  have sz := range_length _ _ _ _ h
  obtain ⟨y0,y1,y2,y3,rfl⟩ := tuple4 xs (by simpa [axesP246] using sz)
  exact iff_of_true rfl rfl
#print axioms domainP246

theorem routeP247 : Ledger.select 247 = P247 := by rfl
theorem scopeP247 : Certified (Ledger.select 247) axesP247 awardDomain 4 [0] := by
  rw [routeP247]
  exact certify P247 axesP247 awardDomain 4 [0] [1,16,0,19,0,0,0,0,0] rfl rfl rfl
#print axioms routeP247
#print axioms scopeP247

theorem domainP247 : LivesOn (Ledger.select 247) (regular axesP247 awardDomain) := by
  exact exact_area scopeP247 judgeP247 routeP247
#print axioms domainP247

theorem routeP248 : Ledger.select 248 = P248 := by rfl
theorem scopeP248 : Certified (Ledger.select 248) axesP248 totalDomain 3 [2] := by
  rw [routeP248]
  exact certify P248 axesP248 totalDomain 3 [2] [1,16,0,30,0,0,0,0,0] rfl rfl rfl
#print axioms routeP248
#print axioms scopeP248

theorem domainP248 : LivesOn (Ledger.select 248) (regular axesP248 totalDomain) := by
  exact exact_area scopeP248 judgeP248 routeP248
#print axioms domainP248

theorem routeP249 : Ledger.select 249 = P249 := by rfl
theorem scopeP249 : Certified (Ledger.select 249) axesP249 totalDomain 4 [2] := by
  rw [routeP249]
  exact certify P249 axesP249 totalDomain 4 [2] [1,11,0,30,0,0,0,0] rfl rfl rfl
#print axioms routeP249
#print axioms scopeP249

theorem domainP249 : LivesOn (Ledger.select 249) (regular axesP249 totalDomain) := by
  exact exact_area scopeP249 judgeP249 routeP249
#print axioms domainP249

theorem routeP250 : Ledger.select 250 = P250 := by rfl
theorem scopeP250 : Certified (Ledger.select 250) axesP250 totalDomain 3 [2] := by
  rw [routeP250]
  exact certify P250 axesP250 totalDomain 3 [2] [1,16,0,30,0,0,0,0,0] rfl rfl rfl
#print axioms routeP250
#print axioms scopeP250

theorem domainP250 : LivesOn (Ledger.select 250) (regular axesP250 totalDomain) := by
  exact exact_area scopeP250 judgeP250 routeP250
#print axioms domainP250

end Ledger.Audit
