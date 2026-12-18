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

theorem routeP229 : Ledger.select 229 = P229 := by rfl
theorem scopeP229 : Certified (Ledger.select 229) axesP229 totalDomain 5 [3] := by
  rw [routeP229]
  exact certify P229 axesP229 totalDomain 5 [3] [1,11,0,31,0,0,0,0,0] rfl rfl rfl
#print axioms routeP229
#print axioms scopeP229

theorem domainP229 : LivesOn (Ledger.select 229) (regular axesP229 totalDomain) := by
  exact exact_area scopeP229 judgeP229 routeP229
#print axioms domainP229

theorem routeP230 : Ledger.select 230 = P230 := by rfl
theorem scopeP230 : Certified (Ledger.select 230) axesP230 totalDomain 4 [2] := by
  rw [routeP230]
  exact certify P230 axesP230 totalDomain 4 [2] [1,6,0,6,0,0,50,0,40,0] rfl rfl rfl
#print axioms routeP230
#print axioms scopeP230

theorem domainP230 : LivesOn (Ledger.select 230) (broad axesP230 7 (fun _ => true) totalDomain) := by
  apply interval_area scopeP230 _ _ judgeP230 routeP230
  intro c t k l m xs h
  have sz := range_length _ _ _ _ h
  obtain ⟨y0,y1,y2,y3,rfl⟩ := tuple4 xs (by simpa [axesP230] using sz)
  exact iff_of_true rfl rfl
#print axioms domainP230

theorem routeP231 : Ledger.select 231 = P231 := by rfl
theorem scopeP231 : Certified (Ledger.select 231) axesP231 totalDomain 4 [2] := by
  rw [routeP231]
  exact certify P231 axesP231 totalDomain 4 [2] [1,6,0,6,0,0,0,0,0,1] rfl rfl rfl
#print axioms routeP231
#print axioms scopeP231

theorem domainP231 : LivesOn (Ledger.select 231) (regular axesP231 totalDomain) := by
  exact exact_area scopeP231 judgeP231 routeP231
#print axioms domainP231

theorem routeP232 : Ledger.select 232 = P232 := by rfl
theorem scopeP232 : Certified (Ledger.select 232) axesP232 totalDomain 3 [1] := by
  rw [routeP232]
  exact certify P232 axesP232 totalDomain 3 [1] [1,4,0,5,0,0,0,0] rfl rfl rfl
#print axioms routeP232
#print axioms scopeP232

theorem domainP232 : LivesOn (Ledger.select 232) (regular axesP232 totalDomain) := by
  exact exact_area scopeP232 judgeP232 routeP232
#print axioms domainP232

theorem routeP233 : Ledger.select 233 = P233 := by rfl
theorem scopeP233 : Certified (Ledger.select 233) axesP233 totalDomain 3 [1] := by
  rw [routeP233]
  exact certify P233 axesP233 totalDomain 3 [1] [1,4,0,4,0,0,0,5] rfl rfl rfl
#print axioms routeP233
#print axioms scopeP233

theorem domainP233 : LivesOn (Ledger.select 233) (regular axesP233 totalDomain) := by
  exact exact_area scopeP233 judgeP233 routeP233
#print axioms domainP233

theorem routeP234 : Ledger.select 234 = P234 := by rfl
theorem scopeP234 : Certified (Ledger.select 234) axesP234 totalDomain 3 [1] := by
  rw [routeP234]
  exact certify P234 axesP234 totalDomain 3 [1] [1,4,0,5,0,0,0,0,4] rfl rfl rfl
#print axioms routeP234
#print axioms scopeP234

theorem domainP234 : LivesOn (Ledger.select 234) (regular axesP234 totalDomain) := by
  exact exact_area scopeP234 judgeP234 routeP234
#print axioms domainP234

theorem routeP235 : Ledger.select 235 = P235 := by rfl
theorem scopeP235 : Certified (Ledger.select 235) axesP235 totalDomain 3 [1] := by
  rw [routeP235]
  exact certify P235 axesP235 totalDomain 3 [1] [1,4,0,6,0,0,0,0,0] rfl rfl rfl
#print axioms routeP235
#print axioms scopeP235

theorem domainP235 : LivesOn (Ledger.select 235) (regular axesP235 totalDomain) := by
  exact exact_area scopeP235 judgeP235 routeP235
#print axioms domainP235

theorem routeP236 : Ledger.select 236 = P236 := by rfl
theorem scopeP236 : Certified (Ledger.select 236) axesP236 totalDomain 3 [1] := by
  rw [routeP236]
  exact certify P236 axesP236 totalDomain 3 [1] [1,5,0,5,0,0,0,0,0] rfl rfl rfl
#print axioms routeP236
#print axioms scopeP236

theorem domainP236 : LivesOn (Ledger.select 236) (regular axesP236 totalDomain) := by
  exact exact_area scopeP236 judgeP236 routeP236
#print axioms domainP236

theorem routeP237 : Ledger.select 237 = P237 := by rfl
theorem scopeP237 : Certified (Ledger.select 237) axesP237 totalDomain 3 [2] := by
  rw [routeP237]
  exact certify P237 axesP237 totalDomain 3 [2] [1,5,0,5,0,0,0,0,0] rfl rfl rfl
#print axioms routeP237
#print axioms scopeP237

theorem domainP237 : LivesOn (Ledger.select 237) (regular axesP237 totalDomain) := by
  exact exact_area scopeP237 judgeP237 routeP237
#print axioms domainP237

theorem routeP238 : Ledger.select 238 = P238 := by rfl
theorem scopeP238 : Certified (Ledger.select 238) axesP238 totalDomain 4 [3] := by
  rw [routeP238]
  exact certify P238 axesP238 totalDomain 4 [3] [1,4,0,4,0,0,0,60,1] rfl rfl rfl
#print axioms routeP238
#print axioms scopeP238

theorem domainP238 : LivesOn (Ledger.select 238) (regular axesP238 totalDomain) := by
  exact exact_area scopeP238 judgeP238 routeP238
#print axioms domainP238

theorem routeP239 : Ledger.select 239 = P239 := by rfl
theorem scopeP239 : Certified (Ledger.select 239) axesP239 totalDomain 4 [2] := by
  rw [routeP239]
  exact certify P239 axesP239 totalDomain 4 [2] [1,7,0,7,0,0,0,0,50,10] rfl rfl rfl
#print axioms routeP239
#print axioms scopeP239

theorem domainP239 : LivesOn (Ledger.select 239) (regular axesP239 totalDomain) := by
  exact exact_area scopeP239 judgeP239 routeP239
#print axioms domainP239

theorem routeP240 : Ledger.select 240 = P240 := by rfl
theorem scopeP240 : Certified (Ledger.select 240) axesP240 totalDomain 3 [1] := by
  rw [routeP240]
  exact certify P240 axesP240 totalDomain 3 [1] [1,8,0,10,0,0,1,2,0,0] rfl rfl rfl
#print axioms routeP240
#print axioms scopeP240

theorem domainP240 : LivesOn (Ledger.select 240) (regular axesP240 totalDomain) := by
  exact exact_area scopeP240 judgeP240 routeP240
#print axioms domainP240

end Ledger.Audit
