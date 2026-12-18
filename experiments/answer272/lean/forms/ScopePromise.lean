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

theorem routeP122 : Ledger.select 122 = P122 := by rfl
theorem scopeP122 : Certified (Ledger.select 122) axesP122 totalDomain 3 [1] := by
  rw [routeP122]
  exact certify P122 axesP122 totalDomain 3 [1] [1,16,0,16,0,0,0] rfl rfl rfl
#print axioms routeP122
#print axioms scopeP122

theorem domainP122 : LivesOn (Ledger.select 122) (regular axesP122 totalDomain) := by
  exact exact_area scopeP122 judgeP122 routeP122
#print axioms domainP122

theorem routeP123 : Ledger.select 123 = P123 := by rfl
theorem scopeP123 : Certified (Ledger.select 123) axesP123 totalDomain 3 [0] := by
  rw [routeP123]
  exact certify P123 axesP123 totalDomain 3 [0] [1,16,0,16,0,0,0,0,0] rfl rfl rfl
#print axioms routeP123
#print axioms scopeP123

theorem domainP123 : LivesOn (Ledger.select 123) (regular axesP123 totalDomain) := by
  exact exact_area scopeP123 judgeP123 routeP123
#print axioms domainP123

theorem routeP124 : Ledger.select 124 = P124 := by rfl
theorem scopeP124 : Certified (Ledger.select 124) axesP124 totalDomain 4 [3] := by
  rw [routeP124]
  exact certify P124 axesP124 totalDomain 4 [3] [1,15,0,15,0,0,0,3,0,4] rfl rfl rfl
#print axioms routeP124
#print axioms scopeP124

theorem domainP124 : LivesOn (Ledger.select 124) (regular axesP124 totalDomain) := by
  exact exact_area scopeP124 judgeP124 routeP124
#print axioms domainP124

theorem routeP125 : Ledger.select 125 = P125 := by rfl
theorem scopeP125 : Certified (Ledger.select 125) axesP125 totalDomain 2 [1] := by
  rw [routeP125]
  exact certify P125 axesP125 totalDomain 2 [1] [1,16,0,16,0,0,0,0,0,13] rfl rfl rfl
#print axioms routeP125
#print axioms scopeP125

theorem domainP125 : LivesOn (Ledger.select 125) (broad axesP125 7 (fun x => between 0 x 16) totalDomain) := by
  apply interval_area scopeP125 _ _ judgeP125 routeP125
  intro c t k l m xs h
  have sz := range_length _ _ _ _ h
  obtain ⟨y0,y1,y2,y3,rfl⟩ := tuple4 xs (by simpa [axesP125] using sz)
  exact iff_of_true rfl rfl
#print axioms domainP125

theorem routeP126 : Ledger.select 126 = P126 := by rfl
theorem scopeP126 : Certified (Ledger.select 126) axesP126 totalDomain 4 [1] := by
  rw [routeP126]
  exact certify P126 axesP126 totalDomain 4 [1] [1,18,0,18,0,0,0,0,0,0] rfl rfl rfl
#print axioms routeP126
#print axioms scopeP126

theorem domainP126 : LivesOn (Ledger.select 126) (regular axesP126 totalDomain) := by
  exact exact_area scopeP126 judgeP126 routeP126
#print axioms domainP126

theorem routeP127 : Ledger.select 127 = P127 := by rfl
theorem scopeP127 : Certified (Ledger.select 127) axesP127 totalDomain 3 [1] := by
  rw [routeP127]
  exact certify P127 axesP127 totalDomain 3 [1] [1,13,0,13,0,0,0,0] rfl rfl rfl
#print axioms routeP127
#print axioms scopeP127

theorem domainP127 : LivesOn (Ledger.select 127) (regular axesP127 totalDomain) := by
  exact exact_area scopeP127 judgeP127 routeP127
#print axioms domainP127

theorem routeP128 : Ledger.select 128 = P128 := by rfl
theorem scopeP128 : Certified (Ledger.select 128) axesP128 totalDomain 2 [1] := by
  rw [routeP128]
  exact certify P128 axesP128 totalDomain 2 [1] [1,13,0,13,0,0,0,0,0] rfl rfl rfl
#print axioms routeP128
#print axioms scopeP128

theorem domainP128 : LivesOn (Ledger.select 128) (regular axesP128 totalDomain) := by
  exact exact_area scopeP128 judgeP128 routeP128
#print axioms domainP128

theorem routeP129 : Ledger.select 129 = P129 := by rfl
theorem scopeP129 : Certified (Ledger.select 129) axesP129 totalDomain 3 [2] := by
  rw [routeP129]
  exact certify P129 axesP129 totalDomain 3 [2] [1,13,0,15,0,0,0,0,1] rfl rfl rfl
#print axioms routeP129
#print axioms scopeP129

theorem domainP129 : LivesOn (Ledger.select 129) (regular axesP129 totalDomain) := by
  exact exact_area scopeP129 judgeP129 routeP129
#print axioms domainP129

theorem routeP130 : Ledger.select 130 = P130 := by rfl
theorem scopeP130 : Certified (Ledger.select 130) axesP130 totalDomain 3 [2] := by
  rw [routeP130]
  exact certify P130 axesP130 totalDomain 3 [2] [1,13,0,14,0,0,0,1] rfl rfl rfl
#print axioms routeP130
#print axioms scopeP130

theorem domainP130 : LivesOn (Ledger.select 130) (regular axesP130 totalDomain) := by
  exact exact_area scopeP130 judgeP130 routeP130
#print axioms domainP130

theorem routeP131 : Ledger.select 131 = P131 := by rfl
theorem scopeP131 : Certified (Ledger.select 131) axesP131 totalDomain 2 [1] := by
  rw [routeP131]
  exact certify P131 axesP131 totalDomain 2 [1] [1,14,0,14,0,0,0,1,1,0,0] rfl rfl rfl
#print axioms routeP131
#print axioms scopeP131

theorem domainP131 : LivesOn (Ledger.select 131) (regular axesP131 totalDomain) := by
  exact exact_area scopeP131 judgeP131 routeP131
#print axioms domainP131

theorem routeP132 : Ledger.select 132 = P132 := by rfl
theorem scopeP132 : Certified (Ledger.select 132) axesP132 totalDomain 3 [2] := by
  rw [routeP132]
  exact certify P132 axesP132 totalDomain 3 [2] [1,14,0,14,0,0,0,1,0] rfl rfl rfl
#print axioms routeP132
#print axioms scopeP132

theorem domainP132 : LivesOn (Ledger.select 132) (regular axesP132 totalDomain) := by
  exact exact_area scopeP132 judgeP132 routeP132
#print axioms domainP132

end Ledger.Audit
