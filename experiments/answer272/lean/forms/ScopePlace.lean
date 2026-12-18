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

theorem routeP035 : Ledger.select 35 = P035 := by rfl
theorem scopeP035 : Certified (Ledger.select 35) axesP035 totalDomain 3 [0] := by
  rw [routeP035]
  exact certify P035 axesP035 totalDomain 3 [0] [1,20,0,20,0,0,0,0,21] rfl rfl rfl
#print axioms routeP035
#print axioms scopeP035

theorem domainP035 : LivesOn (Ledger.select 35) (regular axesP035 totalDomain) := by
  exact exact_area scopeP035 judgeP035 routeP035
#print axioms domainP035

theorem routeP036 : Ledger.select 36 = P036 := by rfl
theorem scopeP036 : Certified (Ledger.select 36) axesP036 totalDomain 3 [0] := by
  rw [routeP036]
  exact certify P036 axesP036 totalDomain 3 [0] [1,20,0,20,0,0,31,0,11] rfl rfl rfl
#print axioms routeP036
#print axioms scopeP036

theorem domainP036 : LivesOn (Ledger.select 36) (regular axesP036 totalDomain) := by
  exact exact_area scopeP036 judgeP036 routeP036
#print axioms domainP036

theorem routeP037 : Ledger.select 37 = P037 := by rfl
theorem scopeP037 : Certified (Ledger.select 37) axesP037 totalDomain 3 [0] := by
  rw [routeP037]
  exact certify P037 axesP037 totalDomain 3 [0] [1,20,0,20,0,0,0,0,31] rfl rfl rfl
#print axioms routeP037
#print axioms scopeP037

theorem domainP037 : LivesOn (Ledger.select 37) (regular axesP037 totalDomain) := by
  exact exact_area scopeP037 judgeP037 routeP037
#print axioms domainP037

theorem routeP038 : Ledger.select 38 = P038 := by rfl
theorem scopeP038 : Certified (Ledger.select 38) axesP038 totalDomain 3 [0] := by
  rw [routeP038]
  exact certify P038 axesP038 totalDomain 3 [0] [1,20,0,20,0,0,0,0,0,11] rfl rfl rfl
#print axioms routeP038
#print axioms scopeP038

theorem domainP038 : LivesOn (Ledger.select 38) (regular axesP038 totalDomain) := by
  exact exact_area scopeP038 judgeP038 routeP038
#print axioms domainP038

theorem routeP039 : Ledger.select 39 = P039 := by rfl
theorem scopeP039 : Certified (Ledger.select 39) axesP039 totalDomain 3 [0] := by
  rw [routeP039]
  exact certify P039 axesP039 totalDomain 3 [0] [1,20,0,20,0,0,11,21,0,11] rfl rfl rfl
#print axioms routeP039
#print axioms scopeP039

theorem domainP039 : LivesOn (Ledger.select 39) (regular axesP039 totalDomain) := by
  exact exact_area scopeP039 judgeP039 routeP039
#print axioms domainP039

theorem routeP040 : Ledger.select 40 = P040 := by rfl
theorem scopeP040 : Certified (Ledger.select 40) axesP040 totalDomain 3 [0] := by
  rw [routeP040]
  exact certify P040 axesP040 totalDomain 3 [0] [1,20,0,20,0,0,33,0,21] rfl rfl rfl
#print axioms routeP040
#print axioms scopeP040

theorem domainP040 : LivesOn (Ledger.select 40) (regular axesP040 totalDomain) := by
  exact exact_area scopeP040 judgeP040 routeP040
#print axioms domainP040

theorem routeP041 : Ledger.select 41 = P041 := by rfl
theorem scopeP041 : Certified (Ledger.select 41) axesP041 totalDomain 3 [0] := by
  rw [routeP041]
  exact certify P041 axesP041 totalDomain 3 [0] [1,20,0,20,0,0,11,21,0,11] rfl rfl rfl
#print axioms routeP041
#print axioms scopeP041

theorem domainP041 : LivesOn (Ledger.select 41) (regular axesP041 totalDomain) := by
  exact exact_area scopeP041 judgeP041 routeP041
#print axioms domainP041

theorem routeP042 : Ledger.select 42 = P042 := by rfl
theorem scopeP042 : Certified (Ledger.select 42) axesP042 totalDomain 5 [3,4] := by
  rw [routeP042]
  exact certify P042 axesP042 totalDomain 5 [3,4] [1,7,0,20,0,0,10,7] rfl rfl rfl
#print axioms routeP042
#print axioms scopeP042

theorem domainP042 : LivesOn (Ledger.select 42) (regular axesP042 totalDomain) := by
  exact exact_area scopeP042 judgeP042 routeP042
#print axioms domainP042

theorem pairP042 (v : Facts) (ok : grid axesP042 v = true) (s t : Sheet) (a b : Nat)
    (ha : answer (Ledger.select 42 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 3 ≠ some a ∨ r.get? 4 ≠ some b) :
    accepts (Ledger.select 42 v) t = false :=
  Ledger.Exchange.for_form _ _ _ _ _ _ scopeP042 v ok s t a b ha bad
#print axioms pairP042

theorem routeP043 : Ledger.select 43 = P043 := by rfl
theorem scopeP043 : Certified (Ledger.select 43) axesP043 totalDomain 5 [2] := by
  rw [routeP043]
  exact certify P043 axesP043 totalDomain 5 [2] [1,8,0,20,0,0,0,0] rfl rfl rfl
#print axioms routeP043
#print axioms scopeP043

theorem domainP043 : LivesOn (Ledger.select 43) (regular axesP043 totalDomain) := by
  exact exact_area scopeP043 judgeP043 routeP043
#print axioms domainP043

theorem routeP044 : Ledger.select 44 = P044 := by rfl
theorem scopeP044 : Certified (Ledger.select 44) axesP044 totalDomain 4 [2] := by
  rw [routeP044]
  exact certify P044 axesP044 totalDomain 4 [2] [1,20,0,20,0,0,8,0,0,0] rfl rfl rfl
#print axioms routeP044
#print axioms scopeP044

theorem domainP044 : LivesOn (Ledger.select 44) (regular axesP044 totalDomain) := by
  exact exact_area scopeP044 judgeP044 routeP044
#print axioms domainP044

theorem routeP045 : Ledger.select 45 = P045 := by rfl
theorem scopeP045 : Certified (Ledger.select 45) axesP045 totalDomain 5 [1] := by
  rw [routeP045]
  exact certify P045 axesP045 totalDomain 5 [1] [1,8,0,8,0,0,0,0] rfl rfl rfl
#print axioms routeP045
#print axioms scopeP045

theorem domainP045 : LivesOn (Ledger.select 45) (regular axesP045 totalDomain) := by
  exact exact_area scopeP045 judgeP045 routeP045
#print axioms domainP045

theorem routeP046 : Ledger.select 46 = P046 := by rfl
theorem scopeP046 : Certified (Ledger.select 46) axesP046 totalDomain 3 [1] := by
  rw [routeP046]
  exact certify P046 axesP046 totalDomain 3 [1] [1,1,0,1,0,0,0,0,0,0] rfl rfl rfl
#print axioms routeP046
#print axioms scopeP046

theorem domainP046 : LivesOn (Ledger.select 46) (regular axesP046 totalDomain) := by
  exact exact_area scopeP046 judgeP046 routeP046
#print axioms domainP046

theorem routeP047 : Ledger.select 47 = P047 := by rfl
theorem scopeP047 : Certified (Ledger.select 47) axesP047 totalDomain 3 [2] := by
  rw [routeP047]
  exact certify P047 axesP047 totalDomain 3 [2] [1,20,0,20,0,0,0,0,0] rfl rfl rfl
#print axioms routeP047
#print axioms scopeP047

theorem domainP047 : LivesOn (Ledger.select 47) (regular axesP047 totalDomain) := by
  exact exact_area scopeP047 judgeP047 routeP047
#print axioms domainP047

theorem routeP048 : Ledger.select 48 = P048 := by rfl
theorem scopeP048 : Certified (Ledger.select 48) axesP048 totalDomain 5 [4] := by
  rw [routeP048]
  exact certify P048 axesP048 totalDomain 5 [4] [1,11,0,20,0,0,0,0,100,0] rfl rfl rfl
#print axioms routeP048
#print axioms scopeP048

theorem domainP048 : LivesOn (Ledger.select 48) (broad axesP048 8 (fun _ => true) totalDomain) := by
  apply interval_area scopeP048 _ _ judgeP048 routeP048
  intro c t k l m xs h
  have sz := range_length _ _ _ _ h
  obtain ⟨y0,y1,y2,y3,rfl⟩ := tuple4 xs (by simpa [axesP048] using sz)
  exact iff_of_true rfl rfl
#print axioms domainP048

end Ledger.Audit
