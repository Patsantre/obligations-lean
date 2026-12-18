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

theorem routeP251 : Ledger.select 251 = P251 := by rfl
theorem scopeP251 : Certified (Ledger.select 251) axesP251 totalDomain 3 [2] := by
  rw [routeP251]
  exact certify P251 axesP251 totalDomain 3 [2] [1,12,0,30,0,0,0,40000,0] rfl rfl rfl
#print axioms routeP251
#print axioms scopeP251

theorem domainP251 : LivesOn (Ledger.select 251) (regular axesP251 totalDomain) := by
  exact exact_area scopeP251 judgeP251 routeP251
#print axioms domainP251

theorem routeP252 : Ledger.select 252 = P252 := by rfl
theorem scopeP252 : Certified (Ledger.select 252) axesP252 totalDomain 4 [3] := by
  rw [routeP252]
  exact certify P252 axesP252 totalDomain 4 [3] [1,12,0,30,0,0,0,0,0,11] rfl rfl rfl
#print axioms routeP252
#print axioms scopeP252

theorem domainP252 : LivesOn (Ledger.select 252) (regular axesP252 totalDomain) := by
  exact exact_area scopeP252 judgeP252 routeP252
#print axioms domainP252

theorem routeP253 : Ledger.select 253 = P253 := by rfl
theorem scopeP253 : Certified (Ledger.select 253) axesP253 totalDomain 3 [2] := by
  rw [routeP253]
  exact certify P253 axesP253 totalDomain 3 [2] [1,11,0,30,0,0,0,0] rfl rfl rfl
#print axioms routeP253
#print axioms scopeP253

theorem domainP253 : LivesOn (Ledger.select 253) (regular axesP253 totalDomain) := by
  exact exact_area scopeP253 judgeP253 routeP253
#print axioms domainP253

theorem routeP254 : Ledger.select 254 = P254 := by rfl
theorem scopeP254 : Certified (Ledger.select 254) axesP254 totalDomain 4 [2] := by
  rw [routeP254]
  exact certify P254 axesP254 totalDomain 4 [2] [1,20,0,20,0,0,0,0] rfl rfl rfl
#print axioms routeP254
#print axioms scopeP254

theorem domainP254 : LivesOn (Ledger.select 254) (regular axesP254 totalDomain) := by
  exact exact_area scopeP254 judgeP254 routeP254
#print axioms domainP254

theorem routeP255 : Ledger.select 255 = P255 := by rfl
theorem scopeP255 : Certified (Ledger.select 255) axesP255 totalDomain 4 [1,2] := by
  rw [routeP255]
  exact certify P255 axesP255 totalDomain 4 [1,2] [1,16,0,20,0,0,0,30000] rfl rfl rfl
#print axioms routeP255
#print axioms scopeP255

theorem domainP255 : LivesOn (Ledger.select 255) (regular axesP255 totalDomain) := by
  exact exact_area scopeP255 judgeP255 routeP255
#print axioms domainP255

theorem pairP255 (v : Facts) (ok : grid axesP255 v = true) (s t : Sheet) (a b : Nat)
    (ha : answer (Ledger.select 255 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 1 ≠ some a ∨ r.get? 2 ≠ some b) :
    accepts (Ledger.select 255 v) t = false :=
  Ledger.Exchange.for_form _ _ _ _ _ _ scopeP255 v ok s t a b ha bad
#print axioms pairP255

theorem routeP256 : Ledger.select 256 = P256 := by rfl
theorem scopeP256 : Certified (Ledger.select 256) axesP256 totalDomain 5 [4] := by
  rw [routeP256]
  exact certify P256 axesP256 totalDomain 5 [4] [1,11,0,30,0,0,14,14,0] rfl rfl rfl
#print axioms routeP256
#print axioms scopeP256

theorem domainP256 : LivesOn (Ledger.select 256) (regular axesP256 totalDomain) := by
  exact exact_area scopeP256 judgeP256 routeP256
#print axioms domainP256

theorem routeP257 : Ledger.select 257 = P257 := by rfl
theorem scopeP257 : Certified (Ledger.select 257) axesP257 totalDomain 9 [2] := by
  rw [routeP257]
  exact certify P257 axesP257 totalDomain 9 [2] [1,20,0,20,0,0,0,25,10] rfl rfl rfl
#print axioms routeP257
#print axioms scopeP257

theorem domainP257 : LivesOn (Ledger.select 257) (regular axesP257 totalDomain) := by
  exact exact_area scopeP257 judgeP257 routeP257
#print axioms domainP257

theorem routeP258 : Ledger.select 258 = P258 := by rfl
theorem scopeP258 : Certified (Ledger.select 258) axesP258 totalDomain 4 [3] := by
  rw [routeP258]
  exact certify P258 axesP258 totalDomain 4 [3] [1,18,0,20,0,0,0,0] rfl rfl rfl
#print axioms routeP258
#print axioms scopeP258

theorem domainP258 : LivesOn (Ledger.select 258) (regular axesP258 totalDomain) := by
  exact exact_area scopeP258 judgeP258 routeP258
#print axioms domainP258

theorem routeP259 : Ledger.select 259 = expanded259 := by rfl
theorem scopeP259 : Certified (Ledger.select 259) axesP259 cessionDomain 9 [4] := by
  rw [routeP259]
  exact certify expanded259 axesP259 cessionDomain 9 [4] [1,20,0,20,0,0,9,9,0] rfl rfl rfl
#print axioms routeP259
#print axioms scopeP259

theorem domainP259 : LivesOn (Ledger.select 259) scope259 := by
  exact life259 scopeP259
#print axioms domainP259

theorem routeP260 : Ledger.select 260 = expanded260 := by rfl
theorem scopeP260 : Certified (Ledger.select 260) axesP260 totalDomain 4 [2] := by
  rw [routeP260]
  exact certify expanded260 axesP260 totalDomain 4 [2] [1,12,0,14,0,0,0,0,0] rfl rfl rfl
#print axioms routeP260
#print axioms scopeP260

theorem domainP260 : LivesOn (Ledger.select 260) scope260 := by
  exact life260 scopeP260
#print axioms domainP260

theorem routeP261 : Ledger.select 261 = P261 := by rfl
theorem scopeP261 : Certified (Ledger.select 261) axesP261 totalDomain 6 [3] := by
  rw [routeP261]
  exact certify P261 axesP261 totalDomain 6 [3] [1,9,0,40,0,0,0,0,0] rfl rfl rfl
#print axioms routeP261
#print axioms scopeP261

theorem domainP261 : LivesOn (Ledger.select 261) (regular axesP261 totalDomain) := by
  exact exact_area scopeP261 judgeP261 routeP261
#print axioms domainP261

end Ledger.Audit
