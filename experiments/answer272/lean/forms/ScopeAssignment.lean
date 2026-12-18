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

theorem routeP163 : Ledger.select 163 = P163 := by rfl
theorem scopeP163 : Certified (Ledger.select 163) axesP163 totalDomain 4 [1] := by
  rw [routeP163]
  exact certify P163 axesP163 totalDomain 4 [1] [1,4,0,10,0,0,0,0,0] rfl rfl rfl
#print axioms routeP163
#print axioms scopeP163

theorem domainP163 : LivesOn (Ledger.select 163) (regular axesP163 totalDomain) := by
  exact exact_area scopeP163 judgeP163 routeP163
#print axioms domainP163

theorem routeP164 : Ledger.select 164 = P164 := by rfl
theorem scopeP164 : Certified (Ledger.select 164) axesP164 totalDomain 4 [2] := by
  rw [routeP164]
  exact certify P164 axesP164 totalDomain 4 [2] [1,8,0,8,0,0,0,0,0,0] rfl rfl rfl
#print axioms routeP164
#print axioms scopeP164

theorem domainP164 : LivesOn (Ledger.select 164) (regular axesP164 totalDomain) := by
  exact exact_area scopeP164 judgeP164 routeP164
#print axioms domainP164

theorem routeP165 : Ledger.select 165 = P165 := by rfl
theorem scopeP165 : Certified (Ledger.select 165) axesP165 totalDomain 4 [0] := by
  rw [routeP165]
  exact certify P165 axesP165 totalDomain 4 [0] [1,7,0,12,0,0,8,8] rfl rfl rfl
#print axioms routeP165
#print axioms scopeP165

theorem domainP165 : LivesOn (Ledger.select 165) (regular axesP165 totalDomain) := by
  exact exact_area scopeP165 judgeP165 routeP165
#print axioms domainP165

theorem routeP166 : Ledger.select 166 = P166 := by rfl
theorem scopeP166 : Certified (Ledger.select 166) axesP166 totalDomain 5 [2] := by
  rw [routeP166]
  exact certify P166 axesP166 totalDomain 5 [2] [1,10,0,10,0,0,10,10,5,0] rfl rfl rfl
#print axioms routeP166
#print axioms scopeP166

theorem domainP166 : LivesOn (Ledger.select 166) (regular axesP166 totalDomain) := by
  exact exact_area scopeP166 judgeP166 routeP166
#print axioms domainP166

theorem routeP167 : Ledger.select 167 = P167 := by rfl
theorem scopeP167 : Certified (Ledger.select 167) axesP167 totalDomain 3 [1] := by
  rw [routeP167]
  exact certify P167 axesP167 totalDomain 3 [1] [1,5,0,5,0,0,0,20,0] rfl rfl rfl
#print axioms routeP167
#print axioms scopeP167

theorem domainP167 : LivesOn (Ledger.select 167) (regular axesP167 totalDomain) := by
  exact exact_area scopeP167 judgeP167 routeP167
#print axioms domainP167

theorem routeP168 : Ledger.select 168 = expanded168 := by rfl
theorem scopeP168 : Certified (Ledger.select 168) axesP168 totalDomain 5 [1,2] := by
  rw [routeP168]
  exact certify expanded168 axesP168 totalDomain 5 [1,2] [1,5,0,5,0,0,0,0,0,0,0] rfl rfl rfl
#print axioms routeP168
#print axioms scopeP168

theorem domainP168 : LivesOn (Ledger.select 168) scope168 := by
  exact life168 scopeP168
#print axioms domainP168

theorem pairP168 (v : Facts) (ok : grid axesP168 v = true) (s t : Sheet) (a b : Nat)
    (ha : answer (Ledger.select 168 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 1 ≠ some a ∨ r.get? 2 ≠ some b) :
    accepts (Ledger.select 168 v) t = false :=
  Ledger.Exchange.for_form _ _ _ _ _ _ scopeP168 v ok s t a b ha bad
#print axioms pairP168

theorem routeP169 : Ledger.select 169 = P169 := by rfl
theorem scopeP169 : Certified (Ledger.select 169) axesP169 totalDomain 4 [2] := by
  rw [routeP169]
  exact certify P169 axesP169 totalDomain 4 [2] [1,5,0,5,0,0,88,0,0] rfl rfl rfl
#print axioms routeP169
#print axioms scopeP169

theorem domainP169 : LivesOn (Ledger.select 169) (regular axesP169 totalDomain) := by
  exact exact_area scopeP169 judgeP169 routeP169
#print axioms domainP169

theorem routeP170 : Ledger.select 170 = P170 := by rfl
theorem scopeP170 : Certified (Ledger.select 170) axesP170 totalDomain 3 [1] := by
  rw [routeP170]
  exact certify P170 axesP170 totalDomain 3 [1] [1,5,0,5,0,0,0,0,0,0] rfl rfl rfl
#print axioms routeP170
#print axioms scopeP170

theorem domainP170 : LivesOn (Ledger.select 170) (regular axesP170 totalDomain) := by
  exact exact_area scopeP170 judgeP170 routeP170
#print axioms domainP170

theorem routeP171 : Ledger.select 171 = P171 := by rfl
theorem scopeP171 : Certified (Ledger.select 171) axesP171 totalDomain 9 [4] := by
  rw [routeP171]
  exact certify P171 axesP171 totalDomain 9 [4] [1,20,0,20,0,0,20,9,0] rfl rfl rfl
#print axioms routeP171
#print axioms scopeP171

theorem domainP171 : LivesOn (Ledger.select 171) (regular axesP171 totalDomain) := by
  exact exact_area scopeP171 judgeP171 routeP171
#print axioms domainP171

theorem routeP172 : Ledger.select 172 = P172 := by rfl
theorem scopeP172 : Certified (Ledger.select 172) axesP172 totalDomain 4 [0] := by
  rw [routeP172]
  exact certify P172 axesP172 totalDomain 4 [0] [1,8,0,12,0,0,0,0,0] rfl rfl rfl
#print axioms routeP172
#print axioms scopeP172

theorem domainP172 : LivesOn (Ledger.select 172) (regular axesP172 totalDomain) := by
  exact exact_area scopeP172 judgeP172 routeP172
#print axioms domainP172

theorem routeP173 : Ledger.select 173 = P173 := by rfl
theorem scopeP173 : Certified (Ledger.select 173) axesP173 totalDomain 5 [3] := by
  rw [routeP173]
  exact certify P173 axesP173 totalDomain 5 [3] [1,8,0,12,0,0,0,0,0,0] rfl rfl rfl
#print axioms routeP173
#print axioms scopeP173

theorem domainP173 : LivesOn (Ledger.select 173) (regular axesP173 totalDomain) := by
  exact exact_area scopeP173 judgeP173 routeP173
#print axioms domainP173

theorem routeP174 : Ledger.select 174 = P174 := by rfl
theorem scopeP174 : Certified (Ledger.select 174) axesP174 totalDomain 4 [2] := by
  rw [routeP174]
  exact certify P174 axesP174 totalDomain 4 [2] [1,12,0,12,0,0,7,0] rfl rfl rfl
#print axioms routeP174
#print axioms scopeP174

theorem domainP174 : LivesOn (Ledger.select 174) (regular axesP174 totalDomain) := by
  exact exact_area scopeP174 judgeP174 routeP174
#print axioms domainP174

theorem routeP175 : Ledger.select 175 = P175 := by rfl
theorem scopeP175 : Certified (Ledger.select 175) axesP175 totalDomain 4 [1] := by
  rw [routeP175]
  exact certify P175 axesP175 totalDomain 4 [1] [1,5,0,5,0,0,0,0,0,1,60] rfl rfl rfl
#print axioms routeP175
#print axioms scopeP175

theorem domainP175 : LivesOn (Ledger.select 175) (regular axesP175 totalDomain) := by
  exact exact_area scopeP175 judgeP175 routeP175
#print axioms domainP175

theorem routeP176 : Ledger.select 176 = P176 := by rfl
theorem scopeP176 : Certified (Ledger.select 176) axesP176 totalDomain 7 [4] := by
  rw [routeP176]
  exact certify P176 axesP176 totalDomain 7 [4] [1,7,0,7,0,0,0,0,10] rfl rfl rfl
#print axioms routeP176
#print axioms scopeP176

theorem domainP176 : LivesOn (Ledger.select 176) (regular axesP176 totalDomain) := by
  exact exact_area scopeP176 judgeP176 routeP176
#print axioms domainP176

theorem routeP177 : Ledger.select 177 = P177 := by rfl
theorem scopeP177 : Certified (Ledger.select 177) axesP177 totalDomain 9 [4] := by
  rw [routeP177]
  exact certify P177 axesP177 totalDomain 9 [4] [1,20,0,20,0,0,0,0,0,0] rfl rfl rfl
#print axioms routeP177
#print axioms scopeP177

theorem domainP177 : LivesOn (Ledger.select 177) (regular axesP177 totalDomain) := by
  exact exact_area scopeP177 judgeP177 routeP177
#print axioms domainP177

theorem routeP178 : Ledger.select 178 = P178 := by rfl
theorem scopeP178 : Certified (Ledger.select 178) axesP178 totalDomain 5 [2] := by
  rw [routeP178]
  exact certify P178 axesP178 totalDomain 5 [2] [1,7,0,8,0,0,0,0,0] rfl rfl rfl
#print axioms routeP178
#print axioms scopeP178

theorem domainP178 : LivesOn (Ledger.select 178) (regular axesP178 totalDomain) := by
  exact exact_area scopeP178 judgeP178 routeP178
#print axioms domainP178

end Ledger.Audit
