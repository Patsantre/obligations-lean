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

theorem routeP067 : Ledger.select 67 = P067 := by rfl
theorem scopeP067 : Certified (Ledger.select 67) axesP067 totalDomain 4 [2] := by
  rw [routeP067]
  exact certify P067 axesP067 totalDomain 4 [2] [1,9,0,20,0,0,0,0,0] rfl rfl rfl
#print axioms routeP067
#print axioms scopeP067

theorem domainP067 : LivesOn (Ledger.select 67) (regular axesP067 totalDomain) := by
  exact exact_area scopeP067 judgeP067 routeP067
#print axioms domainP067

theorem routeP068 : Ledger.select 68 = P068 := by rfl
theorem scopeP068 : Certified (Ledger.select 68) axesP068 totalDomain 5 [3] := by
  rw [routeP068]
  exact certify P068 axesP068 totalDomain 5 [3] [1,10,0,10,0,0,20,59,0] rfl rfl rfl
#print axioms routeP068
#print axioms scopeP068

theorem domainP068 : LivesOn (Ledger.select 68) (regular axesP068 totalDomain) := by
  exact exact_area scopeP068 judgeP068 routeP068
#print axioms domainP068

theorem routeP069 : Ledger.select 69 = P069 := by rfl
theorem scopeP069 : Certified (Ledger.select 69) axesP069 totalDomain 5 [3] := by
  rw [routeP069]
  exact certify P069 axesP069 totalDomain 5 [3] [1,20,0,20,0,0,0,0] rfl rfl rfl
#print axioms routeP069
#print axioms scopeP069

theorem domainP069 : LivesOn (Ledger.select 69) (regular axesP069 totalDomain) := by
  exact exact_area scopeP069 judgeP069 routeP069
#print axioms domainP069

theorem routeP070 : Ledger.select 70 = P070 := by rfl
theorem scopeP070 : Certified (Ledger.select 70) axesP070 totalDomain 3 [1] := by
  rw [routeP070]
  exact certify P070 axesP070 totalDomain 3 [1] [1,10,0,10,0,0,1,0,0] rfl rfl rfl
#print axioms routeP070
#print axioms scopeP070

theorem domainP070 : LivesOn (Ledger.select 70) (regular axesP070 totalDomain) := by
  exact exact_area scopeP070 judgeP070 routeP070
#print axioms domainP070

theorem routeP071 : Ledger.select 71 = P071 := by rfl
theorem scopeP071 : Certified (Ledger.select 71) axesP071 totalDomain 3 [0] := by
  rw [routeP071]
  exact certify P071 axesP071 totalDomain 3 [0] [1,10,0,10,0,0,0,0,0] rfl rfl rfl
#print axioms routeP071
#print axioms scopeP071

theorem domainP071 : LivesOn (Ledger.select 71) (regular axesP071 totalDomain) := by
  exact exact_area scopeP071 judgeP071 routeP071
#print axioms domainP071

theorem routeP072 : Ledger.select 72 = P072 := by rfl
theorem scopeP072 : Certified (Ledger.select 72) axesP072 totalDomain 3 [0] := by
  rw [routeP072]
  exact certify P072 axesP072 totalDomain 3 [0] [1,10,0,10,0,0,0,0,0] rfl rfl rfl
#print axioms routeP072
#print axioms scopeP072

theorem domainP072 : LivesOn (Ledger.select 72) (regular axesP072 totalDomain) := by
  exact exact_area scopeP072 judgeP072 routeP072
#print axioms domainP072

theorem routeP073 : Ledger.select 73 = P073 := by rfl
theorem scopeP073 : Certified (Ledger.select 73) axesP073 totalDomain 3 [0] := by
  rw [routeP073]
  exact certify P073 axesP073 totalDomain 3 [0] [1,10,0,10,0,0,0,20,0] rfl rfl rfl
#print axioms routeP073
#print axioms scopeP073

theorem domainP073 : LivesOn (Ledger.select 73) (regular axesP073 totalDomain) := by
  exact exact_area scopeP073 judgeP073 routeP073
#print axioms domainP073

theorem routeP074 : Ledger.select 74 = P074 := by rfl
theorem scopeP074 : Certified (Ledger.select 74) axesP074 totalDomain 3 [0] := by
  rw [routeP074]
  exact certify P074 axesP074 totalDomain 3 [0] [1,10,0,10,0,0,0,0,0] rfl rfl rfl
#print axioms routeP074
#print axioms scopeP074

theorem domainP074 : LivesOn (Ledger.select 74) (regular axesP074 totalDomain) := by
  exact exact_area scopeP074 judgeP074 routeP074
#print axioms domainP074

theorem routeP075 : Ledger.select 75 = P075 := by rfl
theorem scopeP075 : Certified (Ledger.select 75) axesP075 totalDomain 3 [0] := by
  rw [routeP075]
  exact certify P075 axesP075 totalDomain 3 [0] [1,10,0,10,0,0,1,0,0] rfl rfl rfl
#print axioms routeP075
#print axioms scopeP075

theorem domainP075 : LivesOn (Ledger.select 75) (regular axesP075 totalDomain) := by
  exact exact_area scopeP075 judgeP075 routeP075
#print axioms domainP075

theorem routeP076 : Ledger.select 76 = P076 := by rfl
theorem scopeP076 : Certified (Ledger.select 76) axesP076 totalDomain 5 [0] := by
  rw [routeP076]
  exact certify P076 axesP076 totalDomain 5 [0] [1,5,0,20,0,0,0,0] rfl rfl rfl
#print axioms routeP076
#print axioms scopeP076

theorem domainP076 : LivesOn (Ledger.select 76) (regular axesP076 totalDomain) := by
  exact exact_area scopeP076 judgeP076 routeP076
#print axioms domainP076

theorem routeP077 : Ledger.select 77 = P077 := by rfl
theorem scopeP077 : Certified (Ledger.select 77) axesP077 totalDomain 4 [1] := by
  rw [routeP077]
  exact certify P077 axesP077 totalDomain 4 [1] [1,7,0,20,0,0,0,0] rfl rfl rfl
#print axioms routeP077
#print axioms scopeP077

theorem domainP077 : LivesOn (Ledger.select 77) (regular axesP077 totalDomain) := by
  exact exact_area scopeP077 judgeP077 routeP077
#print axioms domainP077

theorem routeP078 : Ledger.select 78 = P078 := by rfl
theorem scopeP078 : Certified (Ledger.select 78) axesP078 notifyDomain 3 [1] := by
  rw [routeP078]
  exact certify P078 axesP078 notifyDomain 3 [1] [1,22,0,25,0,0,0,0,0] rfl rfl rfl
#print axioms routeP078
#print axioms scopeP078

theorem domainP078 : LivesOn (Ledger.select 78) (regular axesP078 notifyDomain) := by
  exact exact_area scopeP078 judgeP078 routeP078
#print axioms domainP078

theorem routeP079 : Ledger.select 79 = P079 := by rfl
theorem scopeP079 : Certified (Ledger.select 79) axesP079 totalDomain 3 [1] := by
  rw [routeP079]
  exact certify P079 axesP079 totalDomain 3 [1] [1,2,0,2,0,0,0,0] rfl rfl rfl
#print axioms routeP079
#print axioms scopeP079

theorem domainP079 : LivesOn (Ledger.select 79) (regular axesP079 totalDomain) := by
  exact exact_area scopeP079 judgeP079 routeP079
#print axioms domainP079

theorem routeP080 : Ledger.select 80 = P080 := by rfl
theorem scopeP080 : Certified (Ledger.select 80) axesP080 totalDomain 4 [2] := by
  rw [routeP080]
  exact certify P080 axesP080 totalDomain 4 [2] [1,2,0,2,0,0,0,10] rfl rfl rfl
#print axioms routeP080
#print axioms scopeP080

theorem domainP080 : LivesOn (Ledger.select 80) (broad axesP080 6 (fun x => between 0 x 4) totalDomain) := by
  apply interval_area scopeP080 _ _ judgeP080 routeP080
  intro c t k l m xs h
  have sz := range_length _ _ _ _ h
  obtain ⟨y0,y1,rfl⟩ := tuple2 xs (by simpa [axesP080] using sz)
  exact iff_of_true rfl rfl
#print axioms domainP080

theorem routeP081 : Ledger.select 81 = P081 := by rfl
theorem scopeP081 : Certified (Ledger.select 81) axesP081 totalDomain 4 [0] := by
  rw [routeP081]
  exact certify P081 axesP081 totalDomain 4 [0] [1,2,0,2,0,0,2,10,0,0] rfl rfl rfl
#print axioms routeP081
#print axioms scopeP081

theorem domainP081 : LivesOn (Ledger.select 81) (regular axesP081 totalDomain) := by
  exact exact_area scopeP081 judgeP081 routeP081
#print axioms domainP081

theorem routeP082 : Ledger.select 82 = P082 := by rfl
theorem scopeP082 : Certified (Ledger.select 82) axesP082 totalDomain 3 [0] := by
  rw [routeP082]
  exact certify P082 axesP082 totalDomain 3 [0] [1,1,0,3,0,0,0,2,0] rfl rfl rfl
#print axioms routeP082
#print axioms scopeP082

theorem domainP082 : LivesOn (Ledger.select 82) (regular axesP082 totalDomain) := by
  exact exact_area scopeP082 judgeP082 routeP082
#print axioms domainP082

end Ledger.Audit
