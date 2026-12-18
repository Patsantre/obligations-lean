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

theorem routeP217 : Ledger.select 217 = P217 := by rfl
theorem scopeP217 : Certified (Ledger.select 217) axesP217 totalDomain 4 [3] := by
  rw [routeP217]
  exact certify P217 axesP217 totalDomain 4 [3] [1,4,0,10,0,0,4900,2] rfl rfl rfl
#print axioms routeP217
#print axioms scopeP217

theorem domainP217 : LivesOn (Ledger.select 217) (regular axesP217 totalDomain) := by
  exact exact_area scopeP217 judgeP217 routeP217
#print axioms domainP217

theorem routeP218 : Ledger.select 218 = P218 := by rfl
theorem scopeP218 : Certified (Ledger.select 218) axesP218 totalDomain 4 [3] := by
  rw [routeP218]
  exact certify P218 axesP218 totalDomain 4 [3] [1,4,0,4,0,0,0,0,0] rfl rfl rfl
#print axioms routeP218
#print axioms scopeP218

theorem domainP218 : LivesOn (Ledger.select 218) (regular axesP218 totalDomain) := by
  exact exact_area scopeP218 judgeP218 routeP218
#print axioms domainP218

theorem routeP219 : Ledger.select 219 = expanded219 := by rfl
theorem scopeP219 : Certified (Ledger.select 219) axesP219 totalDomain 3 [2] := by
  rw [routeP219]
  exact certify expanded219 axesP219 totalDomain 3 [2] [1,4,0,4,0,0,0,0,3,0] rfl rfl rfl
#print axioms routeP219
#print axioms scopeP219

theorem domainP219 : LivesOn (Ledger.select 219) scope219 := by
  exact life219 scopeP219
#print axioms domainP219

theorem routeP220 : Ledger.select 220 = P220 := by rfl
theorem scopeP220 : Certified (Ledger.select 220) axesP220 totalDomain 4 [3] := by
  rw [routeP220]
  exact certify P220 axesP220 totalDomain 4 [3] [1,4,0,4,0,0,199,0,0] rfl rfl rfl
#print axioms routeP220
#print axioms scopeP220

theorem domainP220 : LivesOn (Ledger.select 220) (regular axesP220 totalDomain) := by
  exact exact_area scopeP220 judgeP220 routeP220
#print axioms domainP220

theorem routeP221 : Ledger.select 221 = P221 := by rfl
theorem scopeP221 : Certified (Ledger.select 221) axesP221 totalDomain 4 [2] := by
  rw [routeP221]
  exact certify P221 axesP221 totalDomain 4 [2] [1,20,0,30,0,0,0,0,0] rfl rfl rfl
#print axioms routeP221
#print axioms scopeP221

theorem domainP221 : LivesOn (Ledger.select 221) (regular axesP221 totalDomain) := by
  exact exact_area scopeP221 judgeP221 routeP221
#print axioms domainP221

theorem routeP222 : Ledger.select 222 = P222 := by rfl
theorem scopeP222 : Certified (Ledger.select 222) axesP222 totalDomain 4 [2] := by
  rw [routeP222]
  exact certify P222 axesP222 totalDomain 4 [2] [1,17,0,30,0,0,99,399,0] rfl rfl rfl
#print axioms routeP222
#print axioms scopeP222

theorem domainP222 : LivesOn (Ledger.select 222) (regular axesP222 totalDomain) := by
  exact exact_area scopeP222 judgeP222 routeP222
#print axioms domainP222

theorem routeP223 : Ledger.select 223 = P223 := by rfl
theorem scopeP223 : Certified (Ledger.select 223) axesP223 totalDomain 3 [2] := by
  rw [routeP223]
  exact certify P223 axesP223 totalDomain 3 [2] [1,16,0,30,0,0,0,0,0] rfl rfl rfl
#print axioms routeP223
#print axioms scopeP223

theorem domainP223 : LivesOn (Ledger.select 223) (regular axesP223 totalDomain) := by
  exact exact_area scopeP223 judgeP223 routeP223
#print axioms domainP223

theorem routeP224 : Ledger.select 224 = P224 := by rfl
theorem scopeP224 : Certified (Ledger.select 224) axesP224 totalDomain 4 [0,1] := by
  rw [routeP224]
  exact certify P224 axesP224 totalDomain 4 [0,1] [1,25,0,25,0,0,0,70,0] rfl rfl rfl
#print axioms routeP224
#print axioms scopeP224

theorem domainP224 : LivesOn (Ledger.select 224) (regular axesP224 totalDomain) := by
  exact exact_area scopeP224 judgeP224 routeP224
#print axioms domainP224

theorem pairP224 (v : Facts) (ok : grid axesP224 v = true) (s t : Sheet) (a b : Nat)
    (ha : answer (Ledger.select 224 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 0 ≠ some a ∨ r.get? 1 ≠ some b) :
    accepts (Ledger.select 224 v) t = false :=
  Ledger.Exchange.for_form _ _ _ _ _ _ scopeP224 v ok s t a b ha bad
#print axioms pairP224

theorem routeP225 : Ledger.select 225 = P225 := by rfl
theorem scopeP225 : Certified (Ledger.select 225) axesP225 intervalDomain 4 [2] := by
  rw [routeP225]
  exact certify P225 axesP225 intervalDomain 4 [2] [1,10,0,10,0,0,3,3,81] rfl rfl rfl
#print axioms routeP225
#print axioms scopeP225

theorem domainP225 : LivesOn (Ledger.select 225) (regular axesP225 intervalDomain) := by
  exact exact_area scopeP225 judgeP225 routeP225
#print axioms domainP225

theorem routeP226 : Ledger.select 226 = P226 := by rfl
theorem scopeP226 : Certified (Ledger.select 226) axesP226 totalDomain 5 [3] := by
  rw [routeP226]
  exact certify P226 axesP226 totalDomain 5 [3] [1,11,0,31,0,0,80,0,0] rfl rfl rfl
#print axioms routeP226
#print axioms scopeP226

theorem domainP226 : LivesOn (Ledger.select 226) (regular axesP226 totalDomain) := by
  exact exact_area scopeP226 judgeP226 routeP226
#print axioms domainP226

theorem routeP227 : Ledger.select 227 = P227 := by rfl
theorem scopeP227 : Certified (Ledger.select 227) axesP227 totalDomain 4 [2] := by
  rw [routeP227]
  exact certify P227 axesP227 totalDomain 4 [2] [1,12,0,31,0,0,0,50000,0] rfl rfl rfl
#print axioms routeP227
#print axioms scopeP227

theorem domainP227 : LivesOn (Ledger.select 227) (regular axesP227 totalDomain) := by
  exact exact_area scopeP227 judgeP227 routeP227
#print axioms domainP227

theorem routeP228 : Ledger.select 228 = P228 := by rfl
theorem scopeP228 : Certified (Ledger.select 228) axesP228 totalDomain 4 [3] := by
  rw [routeP228]
  exact certify P228 axesP228 totalDomain 4 [3] [1,22,0,30,0,0,0,2,50] rfl rfl rfl
#print axioms routeP228
#print axioms scopeP228

theorem domainP228 : LivesOn (Ledger.select 228) (regular axesP228 totalDomain) := by
  exact exact_area scopeP228 judgeP228 routeP228
#print axioms domainP228

end Ledger.Audit
