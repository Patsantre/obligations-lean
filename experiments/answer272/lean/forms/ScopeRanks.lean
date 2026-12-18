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

theorem routeP015 : Ledger.select 15 = P015 := by rfl
theorem scopeP015 : Certified (Ledger.select 15) axesP015 totalDomain 4 [3] := by
  rw [routeP015]
  exact certify P015 axesP015 totalDomain 4 [3] [1,20,0,20,0,0,0,0,8,7] rfl rfl rfl
#print axioms routeP015
#print axioms scopeP015

theorem domainP015 : LivesOn (Ledger.select 15) (regular axesP015 totalDomain) := by
  exact exact_area scopeP015 judgeP015 routeP015
#print axioms domainP015

theorem routeP016 : Ledger.select 16 = P016 := by rfl
theorem scopeP016 : Certified (Ledger.select 16) axesP016 totalDomain 4 [1] := by
  rw [routeP016]
  exact certify P016 axesP016 totalDomain 4 [1] [1,20,0,20,0,0,15,0] rfl rfl rfl
#print axioms routeP016
#print axioms scopeP016

theorem domainP016 : LivesOn (Ledger.select 16) (regular axesP016 totalDomain) := by
  exact exact_area scopeP016 judgeP016 routeP016
#print axioms domainP016

theorem routeP017 : Ledger.select 17 = P017 := by rfl
theorem scopeP017 : Certified (Ledger.select 17) axesP017 totalDomain 4 [2] := by
  rw [routeP017]
  exact certify P017 axesP017 totalDomain 4 [2] [1,20,0,20,0,0,15,0] rfl rfl rfl
#print axioms routeP017
#print axioms scopeP017

theorem domainP017 : LivesOn (Ledger.select 17) (regular axesP017 totalDomain) := by
  exact exact_area scopeP017 judgeP017 routeP017
#print axioms domainP017

theorem routeP018 : Ledger.select 18 = P018 := by rfl
theorem scopeP018 : Certified (Ledger.select 18) axesP018 totalDomain 3 [2] := by
  rw [routeP018]
  exact certify P018 axesP018 totalDomain 3 [2] [1,20,0,20,0,0,10,0,0] rfl rfl rfl
#print axioms routeP018
#print axioms scopeP018

theorem domainP018 : LivesOn (Ledger.select 18) (regular axesP018 totalDomain) := by
  exact exact_area scopeP018 judgeP018 routeP018
#print axioms domainP018

theorem routeP019 : Ledger.select 19 = P019 := by rfl
theorem scopeP019 : Certified (Ledger.select 19) axesP019 totalDomain 5 [2] := by
  rw [routeP019]
  exact certify P019 axesP019 totalDomain 5 [2] [1,20,0,20,0,0,0,0,0,0] rfl rfl rfl
#print axioms routeP019
#print axioms scopeP019

theorem domainP019 : LivesOn (Ledger.select 19) (broad axesP019 9 (fun _ => true) totalDomain) := by
  apply interval_area scopeP019 _ _ judgeP019 routeP019
  intro c t k l m xs h
  have sz := range_length _ _ _ _ h
  obtain ⟨y0,y1,y2,y3,rfl⟩ := tuple4 xs (by simpa [axesP019] using sz)
  exact iff_of_true rfl rfl
#print axioms domainP019

theorem routeP020 : Ledger.select 20 = P020 := by rfl
theorem scopeP020 : Certified (Ledger.select 20) axesP020 totalDomain 3 [2] := by
  rw [routeP020]
  exact certify P020 axesP020 totalDomain 3 [2] [1,6,0,20,0,0,0,0,0] rfl rfl rfl
#print axioms routeP020
#print axioms scopeP020

theorem domainP020 : LivesOn (Ledger.select 20) (regular axesP020 totalDomain) := by
  exact exact_area scopeP020 judgeP020 routeP020
#print axioms domainP020

theorem routeP021 : Ledger.select 21 = P021 := by rfl
theorem scopeP021 : Certified (Ledger.select 21) axesP021 totalDomain 3 [2] := by
  rw [routeP021]
  exact certify P021 axesP021 totalDomain 3 [2] [1,20,0,20,0,0,0,0,0,0] rfl rfl rfl
#print axioms routeP021
#print axioms scopeP021

theorem domainP021 : LivesOn (Ledger.select 21) (regular axesP021 totalDomain) := by
  exact exact_area scopeP021 judgeP021 routeP021
#print axioms domainP021

theorem routeP022 : Ledger.select 22 = P022 := by rfl
theorem scopeP022 : Certified (Ledger.select 22) axesP022 totalDomain 5 [2] := by
  rw [routeP022]
  exact certify P022 axesP022 totalDomain 5 [2] [1,7,0,20,0,0,5,3,10,0] rfl rfl rfl
#print axioms routeP022
#print axioms scopeP022

theorem domainP022 : LivesOn (Ledger.select 22) (regular axesP022 totalDomain) := by
  exact exact_area scopeP022 judgeP022 routeP022
#print axioms domainP022

theorem routeP023 : Ledger.select 23 = P023 := by rfl
theorem scopeP023 : Certified (Ledger.select 23) axesP023 totalDomain 4 [3] := by
  rw [routeP023]
  exact certify P023 axesP023 totalDomain 4 [3] [1,20,0,20,0,0,0,0,40,0] rfl rfl rfl
#print axioms routeP023
#print axioms scopeP023

theorem domainP023 : LivesOn (Ledger.select 23) (regular axesP023 totalDomain) := by
  exact exact_area scopeP023 judgeP023 routeP023
#print axioms domainP023

theorem routeP024 : Ledger.select 24 = P024 := by rfl
theorem scopeP024 : Certified (Ledger.select 24) axesP024 totalDomain 4 [1] := by
  rw [routeP024]
  exact certify P024 axesP024 totalDomain 4 [1] [1,3,0,20,0,0,20,0] rfl rfl rfl
#print axioms routeP024
#print axioms scopeP024

theorem domainP024 : LivesOn (Ledger.select 24) (regular axesP024 totalDomain) := by
  exact exact_area scopeP024 judgeP024 routeP024
#print axioms domainP024

end Ledger.Audit
