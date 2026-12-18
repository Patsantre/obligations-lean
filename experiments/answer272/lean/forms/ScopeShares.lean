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

theorem routeP049 : Ledger.select 49 = P049 := by rfl
theorem scopeP049 : Certified (Ledger.select 49) axesP049 totalDomain 6 [2] := by
  rw [routeP049]
  exact certify P049 axesP049 totalDomain 6 [2] [1,20,0,20,0,0,9,0,0] rfl rfl rfl
#print axioms routeP049
#print axioms scopeP049

theorem domainP049 : LivesOn (Ledger.select 49) (broad axesP049 6 (fun _ => true) totalDomain) := by
  apply interval_area scopeP049 _ _ judgeP049 routeP049
  intro c t k l m xs h
  have sz := range_length _ _ _ _ h
  obtain ⟨y0,y1,y2,rfl⟩ := tuple3 xs (by simpa [axesP049] using sz)
  exact iff_of_true rfl rfl
#print axioms domainP049

theorem routeP050 : Ledger.select 50 = P050 := by rfl
theorem scopeP050 : Certified (Ledger.select 50) axesP050 totalDomain 5 [3] := by
  rw [routeP050]
  exact certify P050 axesP050 totalDomain 5 [3] [1,20,0,20,0,0,1,0,30] rfl rfl rfl
#print axioms routeP050
#print axioms scopeP050

theorem domainP050 : LivesOn (Ledger.select 50) (regular axesP050 totalDomain) := by
  exact exact_area scopeP050 judgeP050 routeP050
#print axioms domainP050

theorem routeP051 : Ledger.select 51 = P051 := by rfl
theorem scopeP051 : Certified (Ledger.select 51) axesP051 totalDomain 5 [2] := by
  rw [routeP051]
  exact certify P051 axesP051 totalDomain 5 [2] [1,20,0,20,0,0,0,0,30] rfl rfl rfl
#print axioms routeP051
#print axioms scopeP051

theorem domainP051 : LivesOn (Ledger.select 51) (regular axesP051 totalDomain) := by
  exact exact_area scopeP051 judgeP051 routeP051
#print axioms domainP051

theorem routeP052 : Ledger.select 52 = P052 := by rfl
theorem scopeP052 : Certified (Ledger.select 52) axesP052 totalDomain 5 [4] := by
  rw [routeP052]
  exact certify P052 axesP052 totalDomain 5 [4] [1,20,0,20,0,0,0] rfl rfl rfl
#print axioms routeP052
#print axioms scopeP052

theorem domainP052 : LivesOn (Ledger.select 52) (regular axesP052 totalDomain) := by
  exact exact_area scopeP052 judgeP052 routeP052
#print axioms domainP052

theorem routeP053 : Ledger.select 53 = P053 := by rfl
theorem scopeP053 : Certified (Ledger.select 53) axesP053 totalDomain 3 [0] := by
  rw [routeP053]
  exact certify P053 axesP053 totalDomain 3 [0] [1,20,0,20,0,0,7,1,7] rfl rfl rfl
#print axioms routeP053
#print axioms scopeP053

theorem domainP053 : LivesOn (Ledger.select 53) (regular axesP053 totalDomain) := by
  exact exact_area scopeP053 judgeP053 routeP053
#print axioms domainP053

theorem routeP054 : Ledger.select 54 = P054 := by rfl
theorem scopeP054 : Certified (Ledger.select 54) axesP054 totalDomain 3 [0] := by
  rw [routeP054]
  exact certify P054 axesP054 totalDomain 3 [0] [1,20,0,20,0,0,20,8,1,7] rfl rfl rfl
#print axioms routeP054
#print axioms scopeP054

theorem domainP054 : LivesOn (Ledger.select 54) (regular axesP054 totalDomain) := by
  exact exact_area scopeP054 judgeP054 routeP054
#print axioms domainP054

theorem routeP055 : Ledger.select 55 = P055 := by rfl
theorem scopeP055 : Certified (Ledger.select 55) axesP055 totalDomain 4 [0] := by
  rw [routeP055]
  exact certify P055 axesP055 totalDomain 4 [0] [1,8,0,20,0,0,0,0] rfl rfl rfl
#print axioms routeP055
#print axioms scopeP055

theorem domainP055 : LivesOn (Ledger.select 55) (regular axesP055 totalDomain) := by
  exact exact_area scopeP055 judgeP055 routeP055
#print axioms domainP055

theorem routeP056 : Ledger.select 56 = P056 := by rfl
theorem scopeP056 : Certified (Ledger.select 56) axesP056 totalDomain 4 [0,1] := by
  rw [routeP056]
  exact certify P056 axesP056 totalDomain 4 [0,1] [1,20,0,20,0,0,0,0] rfl rfl rfl
#print axioms routeP056
#print axioms scopeP056

theorem domainP056 : LivesOn (Ledger.select 56) (regular axesP056 totalDomain) := by
  exact exact_area scopeP056 judgeP056 routeP056
#print axioms domainP056

theorem pairP056 (v : Facts) (ok : grid axesP056 v = true) (s t : Sheet) (a b : Nat)
    (ha : answer (Ledger.select 56 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 0 ≠ some a ∨ r.get? 1 ≠ some b) :
    accepts (Ledger.select 56 v) t = false :=
  Ledger.Exchange.for_form _ _ _ _ _ _ scopeP056 v ok s t a b ha bad
#print axioms pairP056

theorem routeP057 : Ledger.select 57 = P057 := by rfl
theorem scopeP057 : Certified (Ledger.select 57) axesP057 totalDomain 5 [0] := by
  rw [routeP057]
  exact certify P057 axesP057 totalDomain 5 [0] [1,20,0,20,0,0,0,0] rfl rfl rfl
#print axioms routeP057
#print axioms scopeP057

theorem domainP057 : LivesOn (Ledger.select 57) (regular axesP057 totalDomain) := by
  exact exact_area scopeP057 judgeP057 routeP057
#print axioms domainP057

theorem routeP058 : Ledger.select 58 = P058 := by rfl
theorem scopeP058 : Certified (Ledger.select 58) axesP058 totalDomain 3 [2] := by
  rw [routeP058]
  exact certify P058 axesP058 totalDomain 3 [2] [1,20,0,20,0,0,0,0,0,0,0] rfl rfl rfl
#print axioms routeP058
#print axioms scopeP058

theorem domainP058 : LivesOn (Ledger.select 58) (regular axesP058 totalDomain) := by
  exact exact_area scopeP058 judgeP058 routeP058
#print axioms domainP058

theorem routeP059 : Ledger.select 59 = P059 := by rfl
theorem scopeP059 : Certified (Ledger.select 59) axesP059 totalDomain 3 [0] := by
  rw [routeP059]
  exact certify P059 axesP059 totalDomain 3 [0] [1,20,0,20,0,0,0,0] rfl rfl rfl
#print axioms routeP059
#print axioms scopeP059

theorem domainP059 : LivesOn (Ledger.select 59) (regular axesP059 totalDomain) := by
  exact exact_area scopeP059 judgeP059 routeP059
#print axioms domainP059

theorem routeP060 : Ledger.select 60 = P060 := by rfl
theorem scopeP060 : Certified (Ledger.select 60) axesP060 totalDomain 4 [2] := by
  rw [routeP060]
  exact certify P060 axesP060 totalDomain 4 [2] [1,20,0,20,0,0,0,1,0] rfl rfl rfl
#print axioms routeP060
#print axioms scopeP060

theorem domainP060 : LivesOn (Ledger.select 60) (regular axesP060 totalDomain) := by
  exact exact_area scopeP060 judgeP060 routeP060
#print axioms domainP060

theorem routeP061 : Ledger.select 61 = P061 := by rfl
theorem scopeP061 : Certified (Ledger.select 61) axesP061 totalDomain 4 [0] := by
  rw [routeP061]
  exact certify P061 axesP061 totalDomain 4 [0] [1,20,0,20,0,0,30,0,0] rfl rfl rfl
#print axioms routeP061
#print axioms scopeP061

theorem domainP061 : LivesOn (Ledger.select 61) (regular axesP061 totalDomain) := by
  exact exact_area scopeP061 judgeP061 routeP061
#print axioms domainP061

theorem routeP062 : Ledger.select 62 = P062 := by rfl
theorem scopeP062 : Certified (Ledger.select 62) axesP062 totalDomain 3 [1] := by
  rw [routeP062]
  exact certify P062 axesP062 totalDomain 3 [1] [1,20,0,20,0,0,0,0,0,0] rfl rfl rfl
#print axioms routeP062
#print axioms scopeP062

theorem domainP062 : LivesOn (Ledger.select 62) (regular axesP062 totalDomain) := by
  exact exact_area scopeP062 judgeP062 routeP062
#print axioms domainP062

theorem routeP063 : Ledger.select 63 = P063 := by rfl
theorem scopeP063 : Certified (Ledger.select 63) axesP063 totalDomain 5 [4] := by
  rw [routeP063]
  exact certify P063 axesP063 totalDomain 5 [4] [1,20,0,20,0,0,0,0] rfl rfl rfl
#print axioms routeP063
#print axioms scopeP063

theorem domainP063 : LivesOn (Ledger.select 63) (regular axesP063 totalDomain) := by
  exact exact_area scopeP063 judgeP063 routeP063
#print axioms domainP063

theorem routeP064 : Ledger.select 64 = P064 := by rfl
theorem scopeP064 : Certified (Ledger.select 64) axesP064 totalDomain 3 [1] := by
  rw [routeP064]
  exact certify P064 axesP064 totalDomain 3 [1] [1,20,0,20,0,0,0] rfl rfl rfl
#print axioms routeP064
#print axioms scopeP064

theorem domainP064 : LivesOn (Ledger.select 64) (regular axesP064 totalDomain) := by
  exact exact_area scopeP064 judgeP064 routeP064
#print axioms domainP064

theorem routeP065 : Ledger.select 65 = P065 := by rfl
theorem scopeP065 : Certified (Ledger.select 65) axesP065 totalDomain 5 [3] := by
  rw [routeP065]
  exact certify P065 axesP065 totalDomain 5 [3] [1,20,0,20,0,0,119,0,0] rfl rfl rfl
#print axioms routeP065
#print axioms scopeP065

theorem domainP065 : LivesOn (Ledger.select 65) (regular axesP065 totalDomain) := by
  exact exact_area scopeP065 judgeP065 routeP065
#print axioms domainP065

theorem routeP066 : Ledger.select 66 = P066 := by rfl
theorem scopeP066 : Certified (Ledger.select 66) axesP066 totalDomain 4 [0] := by
  rw [routeP066]
  exact certify P066 axesP066 totalDomain 4 [0] [1,10,0,20,0,0,0,0] rfl rfl rfl
#print axioms routeP066
#print axioms scopeP066

theorem domainP066 : LivesOn (Ledger.select 66) (regular axesP066 totalDomain) := by
  exact exact_area scopeP066 judgeP066 routeP066
#print axioms domainP066

end Ledger.Audit
