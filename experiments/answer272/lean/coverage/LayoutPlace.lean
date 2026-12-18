import Extended
import ScopePlace

namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem pageP035 : Page (select 35) (regular axesP035 totalDomain) 3 [0] := by
  apply bound scopeP035 domainP035 (by decide) (by simp)
  exact on_grid scopeP035 domainP035
def cardP035 : Card 35 := ⟨(regular axesP035 totalDomain),3,[0],pageP035⟩

theorem pageP036 : Page (select 36) (regular axesP036 totalDomain) 3 [0] := by
  apply bound scopeP036 domainP036 (by decide) (by simp)
  exact on_grid scopeP036 domainP036
def cardP036 : Card 36 := ⟨(regular axesP036 totalDomain),3,[0],pageP036⟩

theorem pageP037 : Page (select 37) (regular axesP037 totalDomain) 3 [0] := by
  apply bound scopeP037 domainP037 (by decide) (by simp)
  exact on_grid scopeP037 domainP037
def cardP037 : Card 37 := ⟨(regular axesP037 totalDomain),3,[0],pageP037⟩

theorem pageP038 : Page (select 38) (regular axesP038 totalDomain) 3 [0] := by
  apply bound scopeP038 domainP038 (by decide) (by simp)
  exact on_grid scopeP038 domainP038
def cardP038 : Card 38 := ⟨(regular axesP038 totalDomain),3,[0],pageP038⟩

theorem pageP039 : Page (select 39) (regular axesP039 totalDomain) 3 [0] := by
  apply bound scopeP039 domainP039 (by decide) (by simp)
  exact on_grid scopeP039 domainP039
def cardP039 : Card 39 := ⟨(regular axesP039 totalDomain),3,[0],pageP039⟩

theorem pageP040 : Page (select 40) (regular axesP040 totalDomain) 3 [0] := by
  apply bound scopeP040 domainP040 (by decide) (by simp)
  exact on_grid scopeP040 domainP040
def cardP040 : Card 40 := ⟨(regular axesP040 totalDomain),3,[0],pageP040⟩

theorem pageP041 : Page (select 41) (regular axesP041 totalDomain) 3 [0] := by
  apply bound scopeP041 domainP041 (by decide) (by simp)
  exact on_grid scopeP041 domainP041
def cardP041 : Card 41 := ⟨(regular axesP041 totalDomain),3,[0],pageP041⟩

theorem pageP042 : Page (select 42) (regular axesP042 totalDomain) 5 [3,4] := by
  apply bound scopeP042 domainP042 (by decide) (by simp)
  exact on_grid scopeP042 domainP042
def cardP042 : Card 42 := ⟨(regular axesP042 totalDomain),5,[3,4],pageP042⟩

theorem eitherP042 (v : Facts) (s t : Sheet) (a b : Nat)
    (ha : answer (select 42 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 3 ≠ some a ∨ r.get? 4 ≠ some b) :
    accepts (select 42 v) t = false := rejects pageP042 v s t a b ha bad

theorem pageP043 : Page (select 43) (regular axesP043 totalDomain) 5 [2] := by
  apply bound scopeP043 domainP043 (by decide) (by simp)
  exact on_grid scopeP043 domainP043
def cardP043 : Card 43 := ⟨(regular axesP043 totalDomain),5,[2],pageP043⟩

theorem pageP044 : Page (select 44) (regular axesP044 totalDomain) 4 [2] := by
  apply bound scopeP044 domainP044 (by decide) (by simp)
  exact on_grid scopeP044 domainP044
def cardP044 : Card 44 := ⟨(regular axesP044 totalDomain),4,[2],pageP044⟩

theorem pageP045 : Page (select 45) (regular axesP045 totalDomain) 5 [1] := by
  apply bound scopeP045 domainP045 (by decide) (by simp)
  exact on_grid scopeP045 domainP045
def cardP045 : Card 45 := ⟨(regular axesP045 totalDomain),5,[1],pageP045⟩

theorem pageP046 : Page (select 46) (regular axesP046 totalDomain) 3 [1] := by
  apply bound scopeP046 domainP046 (by decide) (by simp)
  exact on_grid scopeP046 domainP046
def cardP046 : Card 46 := ⟨(regular axesP046 totalDomain),3,[1],pageP046⟩

theorem pageP047 : Page (select 47) (regular axesP047 totalDomain) 3 [2] := by
  apply bound scopeP047 domainP047 (by decide) (by simp)
  exact on_grid scopeP047 domainP047
def cardP047 : Card 47 := ⟨(regular axesP047 totalDomain),3,[2],pageP047⟩

theorem pageP048 : Page (select 48) (broad axesP048 8 (fun _ => true) totalDomain) 5 [4] := by
  apply bound scopeP048 domainP048 (by decide) (by simp)
  rw [routeP048]
  exact fromP048
def cardP048 : Card 48 := ⟨(broad axesP048 8 (fun _ => true) totalDomain),5,[4],pageP048⟩

end Ledger.Layout
