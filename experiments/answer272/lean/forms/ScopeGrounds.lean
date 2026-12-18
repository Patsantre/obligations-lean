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

theorem routeP001 : Ledger.select 1 = P001 := by rfl
theorem scopeP001 : Certified (Ledger.select 1) axesP001 totalDomain 2 [0] := by
  rw [routeP001]
  exact certify P001 axesP001 totalDomain 2 [0] [1,20,0,20,0,0,2,10,7] rfl rfl rfl
#print axioms routeP001
#print axioms scopeP001

theorem domainP001 : LivesOn (Ledger.select 1) (broad axesP001 6 (fun x => between 1 x 20) totalDomain) := by
  apply interval_area scopeP001 _ _ judgeP001 routeP001
  intro c t k l m xs h
  have sz := range_length _ _ _ _ h
  obtain ⟨y0,y1,y2,rfl⟩ := tuple3 xs (by simpa [axesP001] using sz)
  exact iff_of_true rfl rfl
#print axioms domainP001

theorem routeP002 : Ledger.select 2 = P002 := by rfl
theorem scopeP002 : Certified (Ledger.select 2) axesP002 totalDomain 3 [0,1] := by
  rw [routeP002]
  exact certify P002 axesP002 totalDomain 3 [0,1] [1,5,0,6,0,0,0,0,10] rfl rfl rfl
#print axioms routeP002
#print axioms scopeP002

theorem domainP002 : LivesOn (Ledger.select 2) (regular axesP002 totalDomain) := by
  exact exact_area scopeP002 judgeP002 routeP002
#print axioms domainP002

theorem pairP002 (v : Facts) (ok : grid axesP002 v = true) (s t : Sheet) (a b : Nat)
    (ha : answer (Ledger.select 2 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 0 ≠ some a ∨ r.get? 1 ≠ some b) :
    accepts (Ledger.select 2 v) t = false :=
  Ledger.Exchange.for_form _ _ _ _ _ _ scopeP002 v ok s t a b ha bad
#print axioms pairP002

theorem routeP003 : Ledger.select 3 = P003 := by rfl
theorem scopeP003 : Certified (Ledger.select 3) axesP003 totalDomain 3 [0] := by
  rw [routeP003]
  exact certify P003 axesP003 totalDomain 3 [0] [1,20,0,20,0,0,0,0,10,7] rfl rfl rfl
#print axioms routeP003
#print axioms scopeP003

theorem domainP003 : LivesOn (Ledger.select 3) (regular axesP003 totalDomain) := by
  exact exact_area scopeP003 judgeP003 routeP003
#print axioms domainP003

theorem routeP004 : Ledger.select 4 = P004 := by rfl
theorem scopeP004 : Certified (Ledger.select 4) axesP004 totalDomain 3 [1] := by
  rw [routeP004]
  exact certify P004 axesP004 totalDomain 3 [1] [1,20,0,20,0,0,0,0,7] rfl rfl rfl
#print axioms routeP004
#print axioms scopeP004

theorem domainP004 : LivesOn (Ledger.select 4) (regular axesP004 totalDomain) := by
  exact exact_area scopeP004 judgeP004 routeP004
#print axioms domainP004

theorem routeP005 : Ledger.select 5 = P005 := by rfl
theorem scopeP005 : Certified (Ledger.select 5) axesP005 totalDomain 4 [0] := by
  rw [routeP005]
  exact certify P005 axesP005 totalDomain 4 [0] [1,20,0,20,0,0,0,0,40,0] rfl rfl rfl
#print axioms routeP005
#print axioms scopeP005

theorem domainP005 : LivesOn (Ledger.select 5) (regular axesP005 totalDomain) := by
  exact exact_area scopeP005 judgeP005 routeP005
#print axioms domainP005

theorem routeP006 : Ledger.select 6 = P006 := by rfl
theorem scopeP006 : Certified (Ledger.select 6) axesP006 totalDomain 3 [2] := by
  rw [routeP006]
  exact certify P006 axesP006 totalDomain 3 [2] [1,20,0,20,0,0,0,0,0,0,0] rfl rfl rfl
#print axioms routeP006
#print axioms scopeP006

theorem domainP006 : LivesOn (Ledger.select 6) (regular axesP006 totalDomain) := by
  exact exact_area scopeP006 judgeP006 routeP006
#print axioms domainP006

theorem routeP007 : Ledger.select 7 = P007 := by rfl
theorem scopeP007 : Certified (Ledger.select 7) axesP007 totalDomain 4 [2] := by
  rw [routeP007]
  exact certify P007 axesP007 totalDomain 4 [2] [1,20,0,20,0,0,20,0] rfl rfl rfl
#print axioms routeP007
#print axioms scopeP007

theorem domainP007 : LivesOn (Ledger.select 7) (regular axesP007 totalDomain) := by
  exact exact_area scopeP007 judgeP007 routeP007
#print axioms domainP007

theorem routeP008 : Ledger.select 8 = P008 := by rfl
theorem scopeP008 : Certified (Ledger.select 8) axesP008 totalDomain 4 [1,2] := by
  rw [routeP008]
  exact certify P008 axesP008 totalDomain 4 [1,2] [1,20,0,20,0,0,10,10,0,7] rfl rfl rfl
#print axioms routeP008
#print axioms scopeP008

theorem domainP008 : LivesOn (Ledger.select 8) (regular axesP008 totalDomain) := by
  exact exact_area scopeP008 judgeP008 routeP008
#print axioms domainP008

theorem pairP008 (v : Facts) (ok : grid axesP008 v = true) (s t : Sheet) (a b : Nat)
    (ha : answer (Ledger.select 8 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 1 ≠ some a ∨ r.get? 2 ≠ some b) :
    accepts (Ledger.select 8 v) t = false :=
  Ledger.Exchange.for_form _ _ _ _ _ _ scopeP008 v ok s t a b ha bad
#print axioms pairP008

theorem routeP009 : Ledger.select 9 = P009 := by rfl
theorem scopeP009 : Certified (Ledger.select 9) axesP009 totalDomain 3 [2] := by
  rw [routeP009]
  exact certify P009 axesP009 totalDomain 3 [2] [1,20,0,20,0,0,30,10,30] rfl rfl rfl
#print axioms routeP009
#print axioms scopeP009

theorem domainP009 : LivesOn (Ledger.select 9) (regular axesP009 totalDomain) := by
  exact exact_area scopeP009 judgeP009 routeP009
#print axioms domainP009

theorem routeP010 : Ledger.select 10 = P010 := by rfl
theorem scopeP010 : Certified (Ledger.select 10) axesP010 totalDomain 3 [2] := by
  rw [routeP010]
  exact certify P010 axesP010 totalDomain 3 [2] [1,20,0,20,0,0,0,0,1,0] rfl rfl rfl
#print axioms routeP010
#print axioms scopeP010

theorem domainP010 : LivesOn (Ledger.select 10) (regular axesP010 totalDomain) := by
  exact exact_area scopeP010 judgeP010 routeP010
#print axioms domainP010

theorem routeP011 : Ledger.select 11 = P011 := by rfl
theorem scopeP011 : Certified (Ledger.select 11) axesP011 totalDomain 3 [1] := by
  rw [routeP011]
  exact certify P011 axesP011 totalDomain 3 [1] [1,20,0,20,0,0,0,0,1,0] rfl rfl rfl
#print axioms routeP011
#print axioms scopeP011

theorem domainP011 : LivesOn (Ledger.select 11) (regular axesP011 totalDomain) := by
  exact exact_area scopeP011 judgeP011 routeP011
#print axioms domainP011

theorem routeP012 : Ledger.select 12 = P012 := by rfl
theorem scopeP012 : Certified (Ledger.select 12) axesP012 totalDomain 4 [0] := by
  rw [routeP012]
  exact certify P012 axesP012 totalDomain 4 [0] [1,20,0,20,0,0,0,0,0,0] rfl rfl rfl
#print axioms routeP012
#print axioms scopeP012

theorem domainP012 : LivesOn (Ledger.select 12) (regular axesP012 totalDomain) := by
  exact exact_area scopeP012 judgeP012 routeP012
#print axioms domainP012

theorem routeP013 : Ledger.select 13 = P013 := by rfl
theorem scopeP013 : Certified (Ledger.select 13) axesP013 totalDomain 3 [0] := by
  rw [routeP013]
  exact certify P013 axesP013 totalDomain 3 [0] [1,9,0,20,0,0,0] rfl rfl rfl
#print axioms routeP013
#print axioms scopeP013

theorem domainP013 : LivesOn (Ledger.select 13) (regular axesP013 totalDomain) := by
  exact exact_area scopeP013 judgeP013 routeP013
#print axioms domainP013

theorem routeP014 : Ledger.select 14 = P014 := by rfl
theorem scopeP014 : Certified (Ledger.select 14) axesP014 totalDomain 5 [4] := by
  rw [routeP014]
  exact certify P014 axesP014 totalDomain 5 [4] [1,14,0,14,0,0,13,6] rfl rfl rfl
#print axioms routeP014
#print axioms scopeP014

theorem domainP014 : LivesOn (Ledger.select 14) (regular axesP014 totalDomain) := by
  exact exact_area scopeP014 judgeP014 routeP014
#print axioms domainP014

end Ledger.Audit
