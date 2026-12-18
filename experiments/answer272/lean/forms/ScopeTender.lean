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

theorem routeP025 : Ledger.select 25 = P025 := by rfl
theorem scopeP025 : Certified (Ledger.select 25) axesP025 totalDomain 3 [2] := by
  rw [routeP025]
  exact certify P025 axesP025 totalDomain 3 [2] [1,5,0,20,0,0,0,0,0,0,0] rfl rfl rfl
#print axioms routeP025
#print axioms scopeP025

theorem domainP025 : LivesOn (Ledger.select 25) (regular axesP025 totalDomain) := by
  exact exact_area scopeP025 judgeP025 routeP025
#print axioms domainP025

theorem routeP026 : Ledger.select 26 = P026 := by rfl
theorem scopeP026 : Certified (Ledger.select 26) axesP026 totalDomain 3 [0] := by
  rw [routeP026]
  exact certify P026 axesP026 totalDomain 3 [0] [1,20,0,20,0,0,0,0,0] rfl rfl rfl
#print axioms routeP026
#print axioms scopeP026

theorem domainP026 : LivesOn (Ledger.select 26) (regular axesP026 totalDomain) := by
  exact exact_area scopeP026 judgeP026 routeP026
#print axioms domainP026

theorem routeP027 : Ledger.select 27 = P027 := by rfl
theorem scopeP027 : Certified (Ledger.select 27) axesP027 totalDomain 3 [0] := by
  rw [routeP027]
  exact certify P027 axesP027 totalDomain 3 [0] [1,20,0,20,0,0,7,0,0] rfl rfl rfl
#print axioms routeP027
#print axioms scopeP027

theorem domainP027 : LivesOn (Ledger.select 27) (regular axesP027 totalDomain) := by
  exact exact_area scopeP027 judgeP027 routeP027
#print axioms domainP027

theorem routeP028 : Ledger.select 28 = P028 := by rfl
theorem scopeP028 : Certified (Ledger.select 28) axesP028 totalDomain 3 [0] := by
  rw [routeP028]
  exact certify P028 axesP028 totalDomain 3 [0] [1,20,0,20,0,0,0,0,0] rfl rfl rfl
#print axioms routeP028
#print axioms scopeP028

theorem domainP028 : LivesOn (Ledger.select 28) (regular axesP028 totalDomain) := by
  exact exact_area scopeP028 judgeP028 routeP028
#print axioms domainP028

theorem routeP029 : Ledger.select 29 = P029 := by rfl
theorem scopeP029 : Certified (Ledger.select 29) axesP029 totalDomain 5 [1] := by
  rw [routeP029]
  exact certify P029 axesP029 totalDomain 5 [1] [1,9,0,20,0,0,0,8,0,80] rfl rfl rfl
#print axioms routeP029
#print axioms scopeP029

theorem domainP029 : LivesOn (Ledger.select 29) (regular axesP029 totalDomain) := by
  exact exact_area scopeP029 judgeP029 routeP029
#print axioms domainP029

theorem routeP030 : Ledger.select 30 = P030 := by rfl
theorem scopeP030 : Certified (Ledger.select 30) axesP030 totalDomain 5 [2] := by
  rw [routeP030]
  exact certify P030 axesP030 totalDomain 5 [2] [1,20,0,20,0,0,0,0] rfl rfl rfl
#print axioms routeP030
#print axioms scopeP030

theorem domainP030 : LivesOn (Ledger.select 30) (broad axesP030 6 (fun _ => true) totalDomain) := by
  apply interval_area scopeP030 _ _ judgeP030 routeP030
  intro c t k l m xs h
  have sz := range_length _ _ _ _ h
  obtain ⟨y0,y1,rfl⟩ := tuple2 xs (by simpa [axesP030] using sz)
  exact iff_of_true rfl rfl
#print axioms domainP030

theorem routeP031 : Ledger.select 31 = P031 := by rfl
theorem scopeP031 : Certified (Ledger.select 31) axesP031 totalDomain 3 [0,1] := by
  rw [routeP031]
  exact certify P031 axesP031 totalDomain 3 [0,1] [1,20,0,20,0,0,0,0,0,8,0] rfl rfl rfl
#print axioms routeP031
#print axioms scopeP031

theorem domainP031 : LivesOn (Ledger.select 31) (regular axesP031 totalDomain) := by
  exact exact_area scopeP031 judgeP031 routeP031
#print axioms domainP031

theorem pairP031 (v : Facts) (ok : grid axesP031 v = true) (s t : Sheet) (a b : Nat)
    (ha : answer (Ledger.select 31 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 0 ≠ some a ∨ r.get? 1 ≠ some b) :
    accepts (Ledger.select 31 v) t = false :=
  Ledger.Exchange.for_form _ _ _ _ _ _ scopeP031 v ok s t a b ha bad
#print axioms pairP031

theorem routeP032 : Ledger.select 32 = P032 := by rfl
theorem scopeP032 : Certified (Ledger.select 32) axesP032 totalDomain 4 [2] := by
  rw [routeP032]
  exact certify P032 axesP032 totalDomain 4 [2] [1,5,0,20,0,0,5,3] rfl rfl rfl
#print axioms routeP032
#print axioms scopeP032

theorem domainP032 : LivesOn (Ledger.select 32) (regular axesP032 totalDomain) := by
  exact exact_area scopeP032 judgeP032 routeP032
#print axioms domainP032

theorem routeP033 : Ledger.select 33 = P033 := by rfl
theorem scopeP033 : Certified (Ledger.select 33) axesP033 totalDomain 3 [2] := by
  rw [routeP033]
  exact certify P033 axesP033 totalDomain 3 [2] [1,4,0,20,0,0,0] rfl rfl rfl
#print axioms routeP033
#print axioms scopeP033

theorem domainP033 : LivesOn (Ledger.select 33) (regular axesP033 totalDomain) := by
  exact exact_area scopeP033 judgeP033 routeP033
#print axioms domainP033

theorem routeP034 : Ledger.select 34 = P034 := by rfl
theorem scopeP034 : Certified (Ledger.select 34) axesP034 totalDomain 5 [2] := by
  rw [routeP034]
  exact certify P034 axesP034 totalDomain 5 [2] [1,4,0,20,0,0,0,0] rfl rfl rfl
#print axioms routeP034
#print axioms scopeP034

theorem domainP034 : LivesOn (Ledger.select 34) (regular axesP034 totalDomain) := by
  exact exact_area scopeP034 judgeP034 routeP034
#print axioms domainP034

end Ledger.Audit
