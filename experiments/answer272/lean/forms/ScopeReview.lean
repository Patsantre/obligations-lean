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

theorem routeP133 : Ledger.select 133 = P133 := by rfl
theorem scopeP133 : Certified (Ledger.select 133) axesP133 totalDomain 4 [2,3] := by
  rw [routeP133]
  exact certify P133 axesP133 totalDomain 4 [2,3] [1,13,0,15,0,0,0,1] rfl rfl rfl
#print axioms routeP133
#print axioms scopeP133

theorem domainP133 : LivesOn (Ledger.select 133) (regular axesP133 totalDomain) := by
  exact exact_area scopeP133 judgeP133 routeP133
#print axioms domainP133

theorem pairP133 (v : Facts) (ok : grid axesP133 v = true) (s t : Sheet) (a b : Nat)
    (ha : answer (Ledger.select 133 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 2 ≠ some a ∨ r.get? 3 ≠ some b) :
    accepts (Ledger.select 133 v) t = false :=
  Ledger.Exchange.for_form _ _ _ _ _ _ scopeP133 v ok s t a b ha bad
#print axioms pairP133

theorem routeP134 : Ledger.select 134 = P134 := by rfl
theorem scopeP134 : Certified (Ledger.select 134) axesP134 totalDomain 2 [1] := by
  rw [routeP134]
  exact certify P134 axesP134 totalDomain 2 [1] [1,14,0,14,0,0,0,0,0] rfl rfl rfl
#print axioms routeP134
#print axioms scopeP134

theorem domainP134 : LivesOn (Ledger.select 134) (regular axesP134 totalDomain) := by
  exact exact_area scopeP134 judgeP134 routeP134
#print axioms domainP134

theorem routeP135 : Ledger.select 135 = P135 := by rfl
theorem scopeP135 : Certified (Ledger.select 135) axesP135 totalDomain 3 [0] := by
  rw [routeP135]
  exact certify P135 axesP135 totalDomain 3 [0] [1,16,0,16,0,0,14,2,0,0] rfl rfl rfl
#print axioms routeP135
#print axioms scopeP135

theorem domainP135 : LivesOn (Ledger.select 135) (regular axesP135 totalDomain) := by
  exact exact_area scopeP135 judgeP135 routeP135
#print axioms domainP135

theorem routeP136 : Ledger.select 136 = P136 := by rfl
theorem scopeP136 : Certified (Ledger.select 136) axesP136 totalDomain 3 [0] := by
  rw [routeP136]
  exact certify P136 axesP136 totalDomain 3 [0] [1,14,0,14,0,0,0,1,0,0] rfl rfl rfl
#print axioms routeP136
#print axioms scopeP136

theorem domainP136 : LivesOn (Ledger.select 136) (regular axesP136 totalDomain) := by
  exact exact_area scopeP136 judgeP136 routeP136
#print axioms domainP136

theorem routeP137 : Ledger.select 137 = P137 := by rfl
theorem scopeP137 : Certified (Ledger.select 137) axesP137 totalDomain 4 [2] := by
  rw [routeP137]
  exact certify P137 axesP137 totalDomain 4 [2] [1,20,0,20,0,0,0,0,0] rfl rfl rfl
#print axioms routeP137
#print axioms scopeP137

theorem domainP137 : LivesOn (Ledger.select 137) (broad axesP137 7 (fun _ => true) totalDomain) := by
  apply interval_area scopeP137 _ _ judgeP137 routeP137
  intro c t k l m xs h
  have sz := range_length _ _ _ _ h
  obtain ⟨y0,y1,y2,rfl⟩ := tuple3 xs (by simpa [axesP137] using sz)
  exact iff_of_true rfl rfl
#print axioms domainP137

theorem routeP138 : Ledger.select 138 = P138 := by rfl
theorem scopeP138 : Certified (Ledger.select 138) axesP138 totalDomain 4 [3] := by
  rw [routeP138]
  exact certify P138 axesP138 totalDomain 4 [3] [1,18,0,18,0,0,0,13,0] rfl rfl rfl
#print axioms routeP138
#print axioms scopeP138

theorem domainP138 : LivesOn (Ledger.select 138) (regular axesP138 totalDomain) := by
  exact exact_area scopeP138 judgeP138 routeP138
#print axioms domainP138

theorem routeP139 : Ledger.select 139 = P139 := by rfl
theorem scopeP139 : Certified (Ledger.select 139) axesP139 totalDomain 5 [0] := by
  rw [routeP139]
  exact certify P139 axesP139 totalDomain 5 [0] [1,20,0,20,0,0,50,29,40] rfl rfl rfl
#print axioms routeP139
#print axioms scopeP139

theorem domainP139 : LivesOn (Ledger.select 139) (regular axesP139 totalDomain) := by
  exact exact_area scopeP139 judgeP139 routeP139
#print axioms domainP139

theorem routeP140 : Ledger.select 140 = P140 := by rfl
theorem scopeP140 : Certified (Ledger.select 140) axesP140 refusalDomain 4 [0,3] := by
  rw [routeP140]
  exact certify P140 axesP140 refusalDomain 4 [0,3] [1,33,0,33,0,0,4,1,0] rfl rfl rfl
#print axioms routeP140
#print axioms scopeP140

theorem domainP140 : LivesOn (Ledger.select 140) (regular axesP140 refusalDomain) := by
  exact exact_area scopeP140 judgeP140 routeP140
#print axioms domainP140

theorem pairP140 (v : Facts) (ok : grid axesP140 v = true) (s t : Sheet) (a b : Nat)
    (ha : answer (Ledger.select 140 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 0 ≠ some a ∨ r.get? 3 ≠ some b) :
    accepts (Ledger.select 140 v) t = false :=
  Ledger.Exchange.for_form _ _ _ _ _ _ scopeP140 v ok s t a b ha bad
#print axioms pairP140

theorem routeP141 : Ledger.select 141 = P141 := by rfl
theorem scopeP141 : Certified (Ledger.select 141) axesP141 totalDomain 3 [2] := by
  rw [routeP141]
  exact certify P141 axesP141 totalDomain 3 [2] [1,34,0,41,0,0,0,32,7] rfl rfl rfl
#print axioms routeP141
#print axioms scopeP141

theorem domainP141 : LivesOn (Ledger.select 141) (regular axesP141 totalDomain) := by
  exact exact_area scopeP141 judgeP141 routeP141
#print axioms domainP141

theorem routeP142 : Ledger.select 142 = P142 := by rfl
theorem scopeP142 : Certified (Ledger.select 142) axesP142 totalDomain 4 [1] := by
  rw [routeP142]
  exact certify P142 axesP142 totalDomain 4 [1] [1,42,0,42,0,0,0,36,0,0] rfl rfl rfl
#print axioms routeP142
#print axioms scopeP142

theorem domainP142 : LivesOn (Ledger.select 142) (regular axesP142 totalDomain) := by
  exact exact_area scopeP142 judgeP142 routeP142
#print axioms domainP142

end Ledger.Audit
