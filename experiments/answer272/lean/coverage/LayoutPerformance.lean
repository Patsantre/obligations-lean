import Extended
import ScopePerformance

namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem pageP067 : Page (select 67) (regular axesP067 totalDomain) 4 [2] := by
  apply bound scopeP067 domainP067 (by decide) (by simp)
  exact on_grid scopeP067 domainP067
def cardP067 : Card 67 := ⟨(regular axesP067 totalDomain),4,[2],pageP067⟩

theorem pageP068 : Page (select 68) (regular axesP068 totalDomain) 5 [3] := by
  apply bound scopeP068 domainP068 (by decide) (by simp)
  exact on_grid scopeP068 domainP068
def cardP068 : Card 68 := ⟨(regular axesP068 totalDomain),5,[3],pageP068⟩

theorem pageP069 : Page (select 69) (regular axesP069 totalDomain) 5 [3] := by
  apply bound scopeP069 domainP069 (by decide) (by simp)
  exact on_grid scopeP069 domainP069
def cardP069 : Card 69 := ⟨(regular axesP069 totalDomain),5,[3],pageP069⟩

theorem pageP070 : Page (select 70) (regular axesP070 totalDomain) 3 [1] := by
  apply bound scopeP070 domainP070 (by decide) (by simp)
  exact on_grid scopeP070 domainP070
def cardP070 : Card 70 := ⟨(regular axesP070 totalDomain),3,[1],pageP070⟩

theorem pageP071 : Page (select 71) (regular axesP071 totalDomain) 3 [0] := by
  apply bound scopeP071 domainP071 (by decide) (by simp)
  exact on_grid scopeP071 domainP071
def cardP071 : Card 71 := ⟨(regular axesP071 totalDomain),3,[0],pageP071⟩

theorem pageP072 : Page (select 72) (regular axesP072 totalDomain) 3 [0] := by
  apply bound scopeP072 domainP072 (by decide) (by simp)
  exact on_grid scopeP072 domainP072
def cardP072 : Card 72 := ⟨(regular axesP072 totalDomain),3,[0],pageP072⟩

theorem pageP073 : Page (select 73) (regular axesP073 totalDomain) 3 [0] := by
  apply bound scopeP073 domainP073 (by decide) (by simp)
  exact on_grid scopeP073 domainP073
def cardP073 : Card 73 := ⟨(regular axesP073 totalDomain),3,[0],pageP073⟩

theorem pageP074 : Page (select 74) (regular axesP074 totalDomain) 3 [0] := by
  apply bound scopeP074 domainP074 (by decide) (by simp)
  exact on_grid scopeP074 domainP074
def cardP074 : Card 74 := ⟨(regular axesP074 totalDomain),3,[0],pageP074⟩

theorem pageP075 : Page (select 75) (regular axesP075 totalDomain) 3 [0] := by
  apply bound scopeP075 domainP075 (by decide) (by simp)
  exact on_grid scopeP075 domainP075
def cardP075 : Card 75 := ⟨(regular axesP075 totalDomain),3,[0],pageP075⟩

theorem pageP076 : Page (select 76) (regular axesP076 totalDomain) 5 [0] := by
  apply bound scopeP076 domainP076 (by decide) (by simp)
  exact on_grid scopeP076 domainP076
def cardP076 : Card 76 := ⟨(regular axesP076 totalDomain),5,[0],pageP076⟩

theorem pageP077 : Page (select 77) (regular axesP077 totalDomain) 4 [1] := by
  apply bound scopeP077 domainP077 (by decide) (by simp)
  exact on_grid scopeP077 domainP077
def cardP077 : Card 77 := ⟨(regular axesP077 totalDomain),4,[1],pageP077⟩

theorem pageP078 : Page (select 78) (regular axesP078 notifyDomain) 3 [1] := by
  apply bound scopeP078 domainP078 (by decide) (by simp)
  exact on_grid scopeP078 domainP078
def cardP078 : Card 78 := ⟨(regular axesP078 notifyDomain),3,[1],pageP078⟩

theorem pageP079 : Page (select 79) (regular axesP079 totalDomain) 3 [1] := by
  apply bound scopeP079 domainP079 (by decide) (by simp)
  exact on_grid scopeP079 domainP079
def cardP079 : Card 79 := ⟨(regular axesP079 totalDomain),3,[1],pageP079⟩

theorem pageP080 : Page (select 80) (broad axesP080 6 (fun x => between 0 x 4) totalDomain) 4 [2] := by
  apply bound scopeP080 domainP080 (by decide) (by simp)
  rw [routeP080]
  exact fromP080
def cardP080 : Card 80 := ⟨(broad axesP080 6 (fun x => between 0 x 4) totalDomain),4,[2],pageP080⟩

theorem pageP081 : Page (select 81) (regular axesP081 totalDomain) 4 [0] := by
  apply bound scopeP081 domainP081 (by decide) (by simp)
  exact on_grid scopeP081 domainP081
def cardP081 : Card 81 := ⟨(regular axesP081 totalDomain),4,[0],pageP081⟩

theorem pageP082 : Page (select 82) (regular axesP082 totalDomain) 3 [0] := by
  apply bound scopeP082 domainP082 (by decide) (by simp)
  exact on_grid scopeP082 domainP082
def cardP082 : Card 82 := ⟨(regular axesP082 totalDomain),3,[0],pageP082⟩

end Ledger.Layout
