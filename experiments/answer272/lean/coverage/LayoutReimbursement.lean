import Extended
import ScopeReimbursement

namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem pageP143 : Page (select 143) (regular axesP143 totalDomain) 3 [2] := by
  apply bound scopeP143 domainP143 (by decide) (by simp)
  exact on_grid scopeP143 domainP143
def cardP143 : Card 143 := ⟨(regular axesP143 totalDomain),3,[2],pageP143⟩

theorem pageP144 : Page (select 144) scope144 3 [1] := by
  apply bound scopeP144 domainP144 (by decide) (by simp)
  rw [routeP144]
  exact extraP144
def cardP144 : Card 144 := ⟨scope144,3,[1],pageP144⟩

theorem pageP145 : Page (select 145) (regular axesP145 totalDomain) 4 [3] := by
  apply bound scopeP145 domainP145 (by decide) (by simp)
  exact on_grid scopeP145 domainP145
def cardP145 : Card 145 := ⟨(regular axesP145 totalDomain),4,[3],pageP145⟩

theorem pageP146 : Page (select 146) (regular axesP146 totalDomain) 4 [2] := by
  apply bound scopeP146 domainP146 (by decide) (by simp)
  exact on_grid scopeP146 domainP146
def cardP146 : Card 146 := ⟨(regular axesP146 totalDomain),4,[2],pageP146⟩

theorem pageP147 : Page (select 147) (regular axesP147 totalDomain) 5 [4] := by
  apply bound scopeP147 domainP147 (by decide) (by simp)
  exact on_grid scopeP147 domainP147
def cardP147 : Card 147 := ⟨(regular axesP147 totalDomain),5,[4],pageP147⟩

theorem pageP148 : Page (select 148) (regular axesP148 totalDomain) 4 [0] := by
  apply bound scopeP148 domainP148 (by decide) (by simp)
  exact on_grid scopeP148 domainP148
def cardP148 : Card 148 := ⟨(regular axesP148 totalDomain),4,[0],pageP148⟩

theorem pageP149 : Page (select 149) (regular axesP149 totalDomain) 3 [2] := by
  apply bound scopeP149 domainP149 (by decide) (by simp)
  exact on_grid scopeP149 domainP149
def cardP149 : Card 149 := ⟨(regular axesP149 totalDomain),3,[2],pageP149⟩

theorem pageP150 : Page (select 150) (regular axesP150 totalDomain) 5 [3] := by
  apply bound scopeP150 domainP150 (by decide) (by simp)
  exact on_grid scopeP150 domainP150
def cardP150 : Card 150 := ⟨(regular axesP150 totalDomain),5,[3],pageP150⟩

theorem pageP151 : Page (select 151) (regular axesP151 totalDomain) 4 [3] := by
  apply bound scopeP151 domainP151 (by decide) (by simp)
  exact on_grid scopeP151 domainP151
def cardP151 : Card 151 := ⟨(regular axesP151 totalDomain),4,[3],pageP151⟩

theorem pageP152 : Page (select 152) (regular axesP152 totalDomain) 3 [0] := by
  apply bound scopeP152 domainP152 (by decide) (by simp)
  exact on_grid scopeP152 domainP152
def cardP152 : Card 152 := ⟨(regular axesP152 totalDomain),3,[0],pageP152⟩

theorem pageP153 : Page (select 153) (regular axesP153 totalDomain) 3 [0] := by
  apply bound scopeP153 domainP153 (by decide) (by simp)
  exact on_grid scopeP153 domainP153
def cardP153 : Card 153 := ⟨(regular axesP153 totalDomain),3,[0],pageP153⟩

theorem pageP154 : Page (select 154) (regular axesP154 totalDomain) 3 [2] := by
  apply bound scopeP154 domainP154 (by decide) (by simp)
  exact on_grid scopeP154 domainP154
def cardP154 : Card 154 := ⟨(regular axesP154 totalDomain),3,[2],pageP154⟩

end Ledger.Layout
