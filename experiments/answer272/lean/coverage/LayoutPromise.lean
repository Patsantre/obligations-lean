import Extended
import ScopePromise

namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem pageP122 : Page (select 122) (regular axesP122 totalDomain) 3 [1] := by
  apply bound scopeP122 domainP122 (by decide) (by simp)
  exact on_grid scopeP122 domainP122
def cardP122 : Card 122 := ⟨(regular axesP122 totalDomain),3,[1],pageP122⟩

theorem pageP123 : Page (select 123) (regular axesP123 totalDomain) 3 [0] := by
  apply bound scopeP123 domainP123 (by decide) (by simp)
  exact on_grid scopeP123 domainP123
def cardP123 : Card 123 := ⟨(regular axesP123 totalDomain),3,[0],pageP123⟩

theorem pageP124 : Page (select 124) (regular axesP124 totalDomain) 4 [3] := by
  apply bound scopeP124 domainP124 (by decide) (by simp)
  exact on_grid scopeP124 domainP124
def cardP124 : Card 124 := ⟨(regular axesP124 totalDomain),4,[3],pageP124⟩

theorem pageP125 : Page (select 125) (broad axesP125 7 (fun x => between 0 x 16) totalDomain) 2 [1] := by
  apply bound scopeP125 domainP125 (by decide) (by simp)
  rw [routeP125]
  exact fromP125
def cardP125 : Card 125 := ⟨(broad axesP125 7 (fun x => between 0 x 16) totalDomain),2,[1],pageP125⟩

theorem pageP126 : Page (select 126) (regular axesP126 totalDomain) 4 [1] := by
  apply bound scopeP126 domainP126 (by decide) (by simp)
  exact on_grid scopeP126 domainP126
def cardP126 : Card 126 := ⟨(regular axesP126 totalDomain),4,[1],pageP126⟩

theorem pageP127 : Page (select 127) (regular axesP127 totalDomain) 3 [1] := by
  apply bound scopeP127 domainP127 (by decide) (by simp)
  exact on_grid scopeP127 domainP127
def cardP127 : Card 127 := ⟨(regular axesP127 totalDomain),3,[1],pageP127⟩

theorem pageP128 : Page (select 128) (regular axesP128 totalDomain) 2 [1] := by
  apply bound scopeP128 domainP128 (by decide) (by simp)
  exact on_grid scopeP128 domainP128
def cardP128 : Card 128 := ⟨(regular axesP128 totalDomain),2,[1],pageP128⟩

theorem pageP129 : Page (select 129) (regular axesP129 totalDomain) 3 [2] := by
  apply bound scopeP129 domainP129 (by decide) (by simp)
  exact on_grid scopeP129 domainP129
def cardP129 : Card 129 := ⟨(regular axesP129 totalDomain),3,[2],pageP129⟩

theorem pageP130 : Page (select 130) (regular axesP130 totalDomain) 3 [2] := by
  apply bound scopeP130 domainP130 (by decide) (by simp)
  exact on_grid scopeP130 domainP130
def cardP130 : Card 130 := ⟨(regular axesP130 totalDomain),3,[2],pageP130⟩

theorem pageP131 : Page (select 131) (regular axesP131 totalDomain) 2 [1] := by
  apply bound scopeP131 domainP131 (by decide) (by simp)
  exact on_grid scopeP131 domainP131
def cardP131 : Card 131 := ⟨(regular axesP131 totalDomain),2,[1],pageP131⟩

theorem pageP132 : Page (select 132) (regular axesP132 totalDomain) 3 [2] := by
  apply bound scopeP132 domainP132 (by decide) (by simp)
  exact on_grid scopeP132 domainP132
def cardP132 : Card 132 := ⟨(regular axesP132 totalDomain),3,[2],pageP132⟩

end Ledger.Layout
