import Extended
import ScopeEndSurety

namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem pageP112 : Page (select 112) (broad axesP112 6 (fun x => between 0 x 290) totalDomain) 6 [3] := by
  apply bound scopeP112 domainP112 (by decide) (by simp)
  rw [routeP112]
  exact fromP112
def cardP112 : Card 112 := ⟨(broad axesP112 6 (fun x => between 0 x 290) totalDomain),6,[3],pageP112⟩

theorem pageP113 : Page (select 113) (regular axesP113 totalDomain) 3 [1] := by
  apply bound scopeP113 domainP113 (by decide) (by simp)
  exact on_grid scopeP113 domainP113
def cardP113 : Card 113 := ⟨(regular axesP113 totalDomain),3,[1],pageP113⟩

theorem pageP114 : Page (select 114) (regular axesP114 totalDomain) 3 [1] := by
  apply bound scopeP114 domainP114 (by decide) (by simp)
  exact on_grid scopeP114 domainP114
def cardP114 : Card 114 := ⟨(regular axesP114 totalDomain),3,[1],pageP114⟩

theorem pageP115 : Page (select 115) (regular axesP115 totalDomain) 3 [0] := by
  apply bound scopeP115 domainP115 (by decide) (by simp)
  exact on_grid scopeP115 domainP115
def cardP115 : Card 115 := ⟨(regular axesP115 totalDomain),3,[0],pageP115⟩

theorem pageP116 : Page (select 116) (regular axesP116 totalDomain) 4 [2] := by
  apply bound scopeP116 domainP116 (by decide) (by simp)
  exact on_grid scopeP116 domainP116
def cardP116 : Card 116 := ⟨(regular axesP116 totalDomain),4,[2],pageP116⟩

theorem pageP117 : Page (select 117) (regular axesP117 totalDomain) 3 [0] := by
  apply bound scopeP117 domainP117 (by decide) (by simp)
  exact on_grid scopeP117 domainP117
def cardP117 : Card 117 := ⟨(regular axesP117 totalDomain),3,[0],pageP117⟩

theorem pageP118 : Page (select 118) (regular axesP118 totalDomain) 3 [0] := by
  apply bound scopeP118 domainP118 (by decide) (by simp)
  exact on_grid scopeP118 domainP118
def cardP118 : Card 118 := ⟨(regular axesP118 totalDomain),3,[0],pageP118⟩

theorem pageP119 : Page (select 119) (regular axesP119 totalDomain) 3 [1] := by
  apply bound scopeP119 domainP119 (by decide) (by simp)
  exact on_grid scopeP119 domainP119
def cardP119 : Card 119 := ⟨(regular axesP119 totalDomain),3,[1],pageP119⟩

theorem pageP120 : Page (select 120) (regular axesP120 totalDomain) 2 [1] := by
  apply bound scopeP120 domainP120 (by decide) (by simp)
  exact on_grid scopeP120 domainP120
def cardP120 : Card 120 := ⟨(regular axesP120 totalDomain),2,[1],pageP120⟩

theorem pageP121 : Page (select 121) (regular axesP121 totalDomain) 3 [0] := by
  apply bound scopeP121 domainP121 (by decide) (by simp)
  exact on_grid scopeP121 domainP121
def cardP121 : Card 121 := ⟨(regular axesP121 totalDomain),3,[0],pageP121⟩

end Ledger.Layout
