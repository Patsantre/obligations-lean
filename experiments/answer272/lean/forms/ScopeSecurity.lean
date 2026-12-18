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

theorem routeP083 : Ledger.select 83 = P083 := by rfl
theorem scopeP083 : Certified (Ledger.select 83) axesP083 totalDomain 4 [3] := by
  rw [routeP083]
  exact certify P083 axesP083 totalDomain 4 [3] [1,20,0,20,0,0,1,7,0] rfl rfl rfl
#print axioms routeP083
#print axioms scopeP083

theorem domainP083 : LivesOn (Ledger.select 83) (regular axesP083 totalDomain) := by
  exact exact_area scopeP083 judgeP083 routeP083
#print axioms domainP083

theorem routeP084 : Ledger.select 84 = P084 := by rfl
theorem scopeP084 : Certified (Ledger.select 84) axesP084 totalDomain 4 [3] := by
  rw [routeP084]
  exact certify P084 axesP084 totalDomain 4 [3] [1,5,0,20,0,0,0,0,0] rfl rfl rfl
#print axioms routeP084
#print axioms scopeP084

theorem domainP084 : LivesOn (Ledger.select 84) (regular axesP084 totalDomain) := by
  exact exact_area scopeP084 judgeP084 routeP084
#print axioms domainP084

theorem routeP085 : Ledger.select 85 = P085 := by rfl
theorem scopeP085 : Certified (Ledger.select 85) axesP085 totalDomain 4 [3] := by
  rw [routeP085]
  exact certify P085 axesP085 totalDomain 4 [3] [1,7,0,20,0,0,0,0,0] rfl rfl rfl
#print axioms routeP085
#print axioms scopeP085

theorem domainP085 : LivesOn (Ledger.select 85) (regular axesP085 totalDomain) := by
  exact exact_area scopeP085 judgeP085 routeP085
#print axioms domainP085

theorem routeP086 : Ledger.select 86 = P086 := by rfl
theorem scopeP086 : Certified (Ledger.select 86) axesP086 totalDomain 4 [0] := by
  rw [routeP086]
  exact certify P086 axesP086 totalDomain 4 [0] [1,20,0,20,0,0,80,0,0,7] rfl rfl rfl
#print axioms routeP086
#print axioms scopeP086

theorem domainP086 : LivesOn (Ledger.select 86) (regular axesP086 totalDomain) := by
  exact exact_area scopeP086 judgeP086 routeP086
#print axioms domainP086

theorem routeP087 : Ledger.select 87 = P087 := by rfl
theorem scopeP087 : Certified (Ledger.select 87) axesP087 totalDomain 3 [0] := by
  rw [routeP087]
  exact certify P087 axesP087 totalDomain 3 [0] [1,20,0,20,0,0,1499,4] rfl rfl rfl
#print axioms routeP087
#print axioms scopeP087

theorem domainP087 : LivesOn (Ledger.select 87) (regular axesP087 totalDomain) := by
  exact exact_area scopeP087 judgeP087 routeP087
#print axioms domainP087

theorem routeP088 : Ledger.select 88 = P088 := by rfl
theorem scopeP088 : Certified (Ledger.select 88) axesP088 totalDomain 3 [1] := by
  rw [routeP088]
  exact certify P088 axesP088 totalDomain 3 [1] [1,2,0,3,0,0,0,0,0,0] rfl rfl rfl
#print axioms routeP088
#print axioms scopeP088

theorem domainP088 : LivesOn (Ledger.select 88) (regular axesP088 totalDomain) := by
  exact exact_area scopeP088 judgeP088 routeP088
#print axioms domainP088

theorem routeP089 : Ledger.select 89 = P089 := by rfl
theorem scopeP089 : Certified (Ledger.select 89) axesP089 totalDomain 3 [0] := by
  rw [routeP089]
  exact certify P089 axesP089 totalDomain 3 [0] [1,20,0,20,0,0,0,0,4,0,0] rfl rfl rfl
#print axioms routeP089
#print axioms scopeP089

theorem domainP089 : LivesOn (Ledger.select 89) (regular axesP089 totalDomain) := by
  exact exact_area scopeP089 judgeP089 routeP089
#print axioms domainP089

theorem routeP090 : Ledger.select 90 = P090 := by rfl
theorem scopeP090 : Certified (Ledger.select 90) axesP090 totalDomain 3 [2] := by
  rw [routeP090]
  exact certify P090 axesP090 totalDomain 3 [2] [1,20,0,20,0,0,50,0,0] rfl rfl rfl
#print axioms routeP090
#print axioms scopeP090

theorem domainP090 : LivesOn (Ledger.select 90) (regular axesP090 totalDomain) := by
  exact exact_area scopeP090 judgeP090 routeP090
#print axioms domainP090

theorem routeP091 : Ledger.select 91 = P091 := by rfl
theorem scopeP091 : Certified (Ledger.select 91) axesP091 totalDomain 3 [2] := by
  rw [routeP091]
  exact certify P091 axesP091 totalDomain 3 [2] [1,20,0,20,0,0,0,4,0] rfl rfl rfl
#print axioms routeP091
#print axioms scopeP091

theorem domainP091 : LivesOn (Ledger.select 91) (regular axesP091 totalDomain) := by
  exact exact_area scopeP091 judgeP091 routeP091
#print axioms domainP091

theorem routeP092 : Ledger.select 92 = P092 := by rfl
theorem scopeP092 : Certified (Ledger.select 92) axesP092 totalDomain 3 [1] := by
  rw [routeP092]
  exact certify P092 axesP092 totalDomain 3 [1] [1,1,0,3,0,0,0,0,0,0,0] rfl rfl rfl
#print axioms routeP092
#print axioms scopeP092

theorem domainP092 : LivesOn (Ledger.select 92) (broad axesP092 1 (fun x => between 1 x 3) totalDomain) := by
  apply interval_area scopeP092 _ _ judgeP092 routeP092
  intro c t k l m xs h
  have sz := range_length _ _ _ _ h
  obtain ⟨y0,y1,y2,y3,y4,rfl⟩ := tuple5 xs (by simpa [axesP092] using sz)
  exact iff_of_true rfl rfl
#print axioms domainP092

theorem routeP093 : Ledger.select 93 = P093 := by rfl
theorem scopeP093 : Certified (Ledger.select 93) axesP093 totalDomain 3 [1] := by
  rw [routeP093]
  exact certify P093 axesP093 totalDomain 3 [1] [1,20,0,20,0,0,0,0,0] rfl rfl rfl
#print axioms routeP093
#print axioms scopeP093

theorem domainP093 : LivesOn (Ledger.select 93) (regular axesP093 totalDomain) := by
  exact exact_area scopeP093 judgeP093 routeP093
#print axioms domainP093

theorem routeP094 : Ledger.select 94 = P094 := by rfl
theorem scopeP094 : Certified (Ledger.select 94) axesP094 totalDomain 4 [2] := by
  rw [routeP094]
  exact certify P094 axesP094 totalDomain 4 [2] [1,20,0,20,0,0,0,0,0,0] rfl rfl rfl
#print axioms routeP094
#print axioms scopeP094

theorem domainP094 : LivesOn (Ledger.select 94) (regular axesP094 totalDomain) := by
  exact exact_area scopeP094 judgeP094 routeP094
#print axioms domainP094

theorem routeP095 : Ledger.select 95 = P095 := by rfl
theorem scopeP095 : Certified (Ledger.select 95) axesP095 totalDomain 3 [1] := by
  rw [routeP095]
  exact certify P095 axesP095 totalDomain 3 [1] [1,20,0,20,0,0,0,0,0] rfl rfl rfl
#print axioms routeP095
#print axioms scopeP095

theorem domainP095 : LivesOn (Ledger.select 95) (regular axesP095 totalDomain) := by
  exact exact_area scopeP095 judgeP095 routeP095
#print axioms domainP095

theorem routeP096 : Ledger.select 96 = P096 := by rfl
theorem scopeP096 : Certified (Ledger.select 96) axesP096 totalDomain 3 [1] := by
  rw [routeP096]
  exact certify P096 axesP096 totalDomain 3 [1] [1,20,0,20,0,0,0,0,1] rfl rfl rfl
#print axioms routeP096
#print axioms scopeP096

theorem domainP096 : LivesOn (Ledger.select 96) (regular axesP096 totalDomain) := by
  exact exact_area scopeP096 judgeP096 routeP096
#print axioms domainP096

theorem routeP097 : Ledger.select 97 = P097 := by rfl
theorem scopeP097 : Certified (Ledger.select 97) axesP097 totalDomain 3 [1] := by
  rw [routeP097]
  exact certify P097 axesP097 totalDomain 3 [1] [1,20,0,20,0,0,7,0,1,0] rfl rfl rfl
#print axioms routeP097
#print axioms scopeP097

theorem domainP097 : LivesOn (Ledger.select 97) (regular axesP097 totalDomain) := by
  exact exact_area scopeP097 judgeP097 routeP097
#print axioms domainP097

end Ledger.Audit
