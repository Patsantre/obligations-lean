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

theorem routeP179 : Ledger.select 179 = P179 := by rfl
theorem scopeP179 : Certified (Ledger.select 179) axesP179 abuseDomain 4 [3] := by
  rw [routeP179]
  exact certify P179 axesP179 abuseDomain 4 [3] [1,7,0,8,0,0,0,0,0,0] rfl rfl rfl
#print axioms routeP179
#print axioms scopeP179

theorem domainP179 : LivesOn (Ledger.select 179) (regular axesP179 abuseDomain) := by
  exact exact_area scopeP179 judgeP179 routeP179
#print axioms domainP179

theorem routeP180 : Ledger.select 180 = P180 := by rfl
theorem scopeP180 : Certified (Ledger.select 180) axesP180 totalDomain 4 [1] := by
  rw [routeP180]
  exact certify P180 axesP180 totalDomain 4 [1] [1,7,0,8,0,0,0,0,10,5,0] rfl rfl rfl
#print axioms routeP180
#print axioms scopeP180

theorem domainP180 : LivesOn (Ledger.select 180) (regular axesP180 totalDomain) := by
  exact exact_area scopeP180 judgeP180 routeP180
#print axioms domainP180

theorem routeP181 : Ledger.select 181 = P181 := by rfl
theorem scopeP181 : Certified (Ledger.select 181) axesP181 totalDomain 6 [4] := by
  rw [routeP181]
  exact certify P181 axesP181 totalDomain 6 [4] [1,7,0,8,0,0,0,5,0] rfl rfl rfl
#print axioms routeP181
#print axioms scopeP181

theorem domainP181 : LivesOn (Ledger.select 181) (regular axesP181 totalDomain) := by
  exact exact_area scopeP181 judgeP181 routeP181
#print axioms domainP181

theorem routeP182 : Ledger.select 182 = P182 := by rfl
theorem scopeP182 : Certified (Ledger.select 182) axesP182 intervalDomain 4 [2] := by
  rw [routeP182]
  exact certify P182 axesP182 intervalDomain 4 [2] [1,6,0,8,0,0,6,7,3] rfl rfl rfl
#print axioms routeP182
#print axioms scopeP182

theorem domainP182 : LivesOn (Ledger.select 182) (regular axesP182 intervalDomain) := by
  exact exact_area scopeP182 judgeP182 routeP182
#print axioms domainP182

theorem routeP183 : Ledger.select 183 = P183 := by rfl
theorem scopeP183 : Certified (Ledger.select 183) axesP183 totalDomain 4 [1] := by
  rw [routeP183]
  exact certify P183 axesP183 totalDomain 4 [1] [1,4,0,10,0,0,4,20] rfl rfl rfl
#print axioms routeP183
#print axioms scopeP183

theorem domainP183 : LivesOn (Ledger.select 183) (regular axesP183 totalDomain) := by
  exact exact_area scopeP183 judgeP183 routeP183
#print axioms domainP183

theorem routeP184 : Ledger.select 184 = P184 := by rfl
theorem scopeP184 : Certified (Ledger.select 184) axesP184 totalDomain 4 [2] := by
  rw [routeP184]
  exact certify P184 axesP184 totalDomain 4 [2] [1,5,0,5,0,0,1,1,0,0] rfl rfl rfl
#print axioms routeP184
#print axioms scopeP184

theorem domainP184 : LivesOn (Ledger.select 184) (regular axesP184 totalDomain) := by
  exact exact_area scopeP184 judgeP184 routeP184
#print axioms domainP184

theorem routeP185 : Ledger.select 185 = P185 := by rfl
theorem scopeP185 : Certified (Ledger.select 185) axesP185 totalDomain 3 [2] := by
  rw [routeP185]
  exact certify P185 axesP185 totalDomain 3 [2] [1,10,0,10,0,0,1,8,4,7,0] rfl rfl rfl
#print axioms routeP185
#print axioms scopeP185

theorem domainP185 : LivesOn (Ledger.select 185) (regular axesP185 totalDomain) := by
  exact exact_area scopeP185 judgeP185 routeP185
#print axioms domainP185

theorem routeP186 : Ledger.select 186 = P186 := by rfl
theorem scopeP186 : Certified (Ledger.select 186) axesP186 totalDomain 5 [1] := by
  rw [routeP186]
  exact certify P186 axesP186 totalDomain 5 [1] [1,4,0,25,0,0,3999,1] rfl rfl rfl
#print axioms routeP186
#print axioms scopeP186

theorem domainP186 : LivesOn (Ledger.select 186) (broad axesP186 6 (fun _ => true) totalDomain) := by
  apply interval_area scopeP186 _ _ judgeP186 routeP186
  intro c t k l m xs h
  have sz := range_length _ _ _ _ h
  obtain ⟨y0,y1,rfl⟩ := tuple2 xs (by simpa [axesP186] using sz)
  exact iff_of_true rfl rfl
#print axioms domainP186

theorem routeP187 : Ledger.select 187 = P187 := by rfl
theorem scopeP187 : Certified (Ledger.select 187) axesP187 totalDomain 4 [2] := by
  rw [routeP187]
  exact certify P187 axesP187 totalDomain 4 [2] [1,6,0,25,0,0,6,0] rfl rfl rfl
#print axioms routeP187
#print axioms scopeP187

theorem domainP187 : LivesOn (Ledger.select 187) (regular axesP187 totalDomain) := by
  exact exact_area scopeP187 judgeP187 routeP187
#print axioms domainP187

theorem routeP188 : Ledger.select 188 = P188 := by rfl
theorem scopeP188 : Certified (Ledger.select 188) axesP188 totalDomain 5 [0,1] := by
  rw [routeP188]
  exact certify P188 axesP188 totalDomain 5 [0,1] [1,11,0,11,0,0,0,1,0] rfl rfl rfl
#print axioms routeP188
#print axioms scopeP188

theorem domainP188 : LivesOn (Ledger.select 188) (regular axesP188 totalDomain) := by
  exact exact_area scopeP188 judgeP188 routeP188
#print axioms domainP188

theorem pairP188 (v : Facts) (ok : grid axesP188 v = true) (s t : Sheet) (a b : Nat)
    (ha : answer (Ledger.select 188 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 0 ≠ some a ∨ r.get? 1 ≠ some b) :
    accepts (Ledger.select 188 v) t = false :=
  Ledger.Exchange.for_form _ _ _ _ _ _ scopeP188 v ok s t a b ha bad
#print axioms pairP188

theorem routeP189 : Ledger.select 189 = P189 := by rfl
theorem scopeP189 : Certified (Ledger.select 189) axesP189 totalDomain 5 [1] := by
  rw [routeP189]
  exact certify P189 axesP189 totalDomain 5 [1] [1,20,0,25,0,0,1000,0,0] rfl rfl rfl
#print axioms routeP189
#print axioms scopeP189

theorem domainP189 : LivesOn (Ledger.select 189) (regular axesP189 totalDomain) := by
  exact exact_area scopeP189 judgeP189 routeP189
#print axioms domainP189

theorem routeP190 : Ledger.select 190 = P190 := by rfl
theorem scopeP190 : Certified (Ledger.select 190) axesP190 totalDomain 4 [3] := by
  rw [routeP190]
  exact certify P190 axesP190 totalDomain 4 [3] [1,6,0,25,0,0,0,9000] rfl rfl rfl
#print axioms routeP190
#print axioms scopeP190

theorem domainP190 : LivesOn (Ledger.select 190) (regular axesP190 totalDomain) := by
  exact exact_area scopeP190 judgeP190 routeP190
#print axioms domainP190

end Ledger.Audit
