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

theorem routeP098 : Ledger.select 98 = P098 := by rfl
theorem scopeP098 : Certified (Ledger.select 98) axesP098 totalDomain 3 [0] := by
  rw [routeP098]
  exact certify P098 axesP098 totalDomain 3 [0] [1,20,0,20,0,0,0,0,0] rfl rfl rfl
#print axioms routeP098
#print axioms scopeP098

theorem domainP098 : LivesOn (Ledger.select 98) (regular axesP098 totalDomain) := by
  exact exact_area scopeP098 judgeP098 routeP098
#print axioms domainP098

theorem routeP099 : Ledger.select 99 = P099 := by rfl
theorem scopeP099 : Certified (Ledger.select 99) axesP099 totalDomain 3 [1] := by
  rw [routeP099]
  exact certify P099 axesP099 totalDomain 3 [1] [1,20,0,20,0,0,0,0,0] rfl rfl rfl
#print axioms routeP099
#print axioms scopeP099

theorem domainP099 : LivesOn (Ledger.select 99) (regular axesP099 totalDomain) := by
  exact exact_area scopeP099 judgeP099 routeP099
#print axioms domainP099

theorem routeP100 : Ledger.select 100 = P100 := by rfl
theorem scopeP100 : Certified (Ledger.select 100) axesP100 totalDomain 4 [2] := by
  rw [routeP100]
  exact certify P100 axesP100 totalDomain 4 [2] [1,5,0,10,0,0,0,0,4] rfl rfl rfl
#print axioms routeP100
#print axioms scopeP100

theorem domainP100 : LivesOn (Ledger.select 100) (regular axesP100 totalDomain) := by
  exact exact_area scopeP100 judgeP100 routeP100
#print axioms domainP100

theorem routeP101 : Ledger.select 101 = P101 := by rfl
theorem scopeP101 : Certified (Ledger.select 101) axesP101 totalDomain 5 [2] := by
  rw [routeP101]
  exact certify P101 axesP101 totalDomain 5 [2] [1,20,0,20,0,0,19,40,0] rfl rfl rfl
#print axioms routeP101
#print axioms scopeP101

theorem domainP101 : LivesOn (Ledger.select 101) (regular axesP101 totalDomain) := by
  exact exact_area scopeP101 judgeP101 routeP101
#print axioms domainP101

theorem routeP102 : Ledger.select 102 = P102 := by rfl
theorem scopeP102 : Certified (Ledger.select 102) axesP102 totalDomain 3 [0] := by
  rw [routeP102]
  exact certify P102 axesP102 totalDomain 3 [0] [1,20,0,20,0,0,20,0,0,0,0] rfl rfl rfl
#print axioms routeP102
#print axioms scopeP102

theorem domainP102 : LivesOn (Ledger.select 102) (regular axesP102 totalDomain) := by
  exact exact_area scopeP102 judgeP102 routeP102
#print axioms domainP102

theorem routeP103 : Ledger.select 103 = P103 := by rfl
theorem scopeP103 : Certified (Ledger.select 103) axesP103 totalDomain 3 [1] := by
  rw [routeP103]
  exact certify P103 axesP103 totalDomain 3 [1] [1,20,0,20,0,0,0,0] rfl rfl rfl
#print axioms routeP103
#print axioms scopeP103

theorem domainP103 : LivesOn (Ledger.select 103) (regular axesP103 totalDomain) := by
  exact exact_area scopeP103 judgeP103 routeP103
#print axioms domainP103

theorem routeP104 : Ledger.select 104 = P104 := by rfl
theorem scopeP104 : Certified (Ledger.select 104) axesP104 totalDomain 3 [2] := by
  rw [routeP104]
  exact certify P104 axesP104 totalDomain 3 [2] [1,20,0,20,0,0,0,1,0] rfl rfl rfl
#print axioms routeP104
#print axioms scopeP104

theorem domainP104 : LivesOn (Ledger.select 104) (broad axesP104 6 (fun x => between 0 x 4) totalDomain) := by
  apply interval_area scopeP104 _ _ judgeP104 routeP104
  intro c t k l m xs h
  have sz := range_length _ _ _ _ h
  obtain ⟨y0,y1,y2,rfl⟩ := tuple3 xs (by simpa [axesP104] using sz)
  exact iff_of_true rfl rfl
#print axioms domainP104

theorem routeP105 : Ledger.select 105 = P105 := by rfl
theorem scopeP105 : Certified (Ledger.select 105) axesP105 totalDomain 3 [1] := by
  rw [routeP105]
  exact certify P105 axesP105 totalDomain 3 [1] [1,20,0,20,0,0,0,40,0] rfl rfl rfl
#print axioms routeP105
#print axioms scopeP105

theorem domainP105 : LivesOn (Ledger.select 105) (regular axesP105 totalDomain) := by
  exact exact_area scopeP105 judgeP105 routeP105
#print axioms domainP105

theorem routeP106 : Ledger.select 106 = P106 := by rfl
theorem scopeP106 : Certified (Ledger.select 106) axesP106 totalDomain 6 [1] := by
  rw [routeP106]
  exact certify P106 axesP106 totalDomain 6 [1] [1,20,0,20,0,0,5,0] rfl rfl rfl
#print axioms routeP106
#print axioms scopeP106

theorem domainP106 : LivesOn (Ledger.select 106) (regular axesP106 totalDomain) := by
  exact exact_area scopeP106 judgeP106 routeP106
#print axioms domainP106

theorem routeP107 : Ledger.select 107 = P107 := by rfl
theorem scopeP107 : Certified (Ledger.select 107) axesP107 totalDomain 3 [1] := by
  rw [routeP107]
  exact certify P107 axesP107 totalDomain 3 [1] [1,20,0,20,0,0,0,0,0] rfl rfl rfl
#print axioms routeP107
#print axioms scopeP107

theorem domainP107 : LivesOn (Ledger.select 107) (regular axesP107 totalDomain) := by
  exact exact_area scopeP107 judgeP107 routeP107
#print axioms domainP107

theorem routeP108 : Ledger.select 108 = P108 := by rfl
theorem scopeP108 : Certified (Ledger.select 108) axesP108 totalDomain 3 [0] := by
  rw [routeP108]
  exact certify P108 axesP108 totalDomain 3 [0] [1,1,0,4,0,0,0,0] rfl rfl rfl
#print axioms routeP108
#print axioms scopeP108

theorem domainP108 : LivesOn (Ledger.select 108) (regular axesP108 totalDomain) := by
  exact exact_area scopeP108 judgeP108 routeP108
#print axioms domainP108

theorem routeP109 : Ledger.select 109 = P109 := by rfl
theorem scopeP109 : Certified (Ledger.select 109) axesP109 recourseDomain 3 [0] := by
  rw [routeP109]
  exact certify P109 axesP109 recourseDomain 3 [0] [1,1,0,3,0,0,0,0,0] rfl rfl rfl
#print axioms routeP109
#print axioms scopeP109

theorem domainP109 : LivesOn (Ledger.select 109) (regular axesP109 recourseDomain) := by
  exact exact_area scopeP109 judgeP109 routeP109
#print axioms domainP109

theorem routeP110 : Ledger.select 110 = P110 := by rfl
theorem scopeP110 : Certified (Ledger.select 110) axesP110 totalDomain 3 [1] := by
  rw [routeP110]
  exact certify P110 axesP110 totalDomain 3 [1] [1,1,0,4,0,0,0,0,3,0] rfl rfl rfl
#print axioms routeP110
#print axioms scopeP110

theorem domainP110 : LivesOn (Ledger.select 110) (regular axesP110 totalDomain) := by
  exact exact_area scopeP110 judgeP110 routeP110
#print axioms domainP110

theorem routeP111 : Ledger.select 111 = P111 := by rfl
theorem scopeP111 : Certified (Ledger.select 111) axesP111 totalDomain 4 [0,1] := by
  rw [routeP111]
  exact certify P111 axesP111 totalDomain 4 [0,1] [1,6,0,6,0,0,3,4,0,0] rfl rfl rfl
#print axioms routeP111
#print axioms scopeP111

theorem domainP111 : LivesOn (Ledger.select 111) (regular axesP111 totalDomain) := by
  exact exact_area scopeP111 judgeP111 routeP111
#print axioms domainP111

theorem pairP111 (v : Facts) (ok : grid axesP111 v = true) (s t : Sheet) (a b : Nat)
    (ha : answer (Ledger.select 111 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 0 ≠ some a ∨ r.get? 1 ≠ some b) :
    accepts (Ledger.select 111 v) t = false :=
  Ledger.Exchange.for_form _ _ _ _ _ _ scopeP111 v ok s t a b ha bad
#print axioms pairP111

end Ledger.Audit
