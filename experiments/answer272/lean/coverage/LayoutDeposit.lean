import Extended
import ScopeDeposit

namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem pageP155 : Page (select 155) (regular axesP155 totalDomain) 3 [2] := by
  apply bound scopeP155 domainP155 (by decide) (by simp)
  exact on_grid scopeP155 domainP155
def cardP155 : Card 155 := ⟨(regular axesP155 totalDomain),3,[2],pageP155⟩

theorem pageP156 : Page (select 156) (regular axesP156 totalDomain) 5 [1] := by
  apply bound scopeP156 domainP156 (by decide) (by simp)
  exact on_grid scopeP156 domainP156
def cardP156 : Card 156 := ⟨(regular axesP156 totalDomain),5,[1],pageP156⟩

theorem pageP157 : Page (select 157) (regular axesP157 totalDomain) 6 [5] := by
  apply bound scopeP157 domainP157 (by decide) (by simp)
  exact on_grid scopeP157 domainP157
def cardP157 : Card 157 := ⟨(regular axesP157 totalDomain),6,[5],pageP157⟩

theorem pageP158 : Page (select 158) (regular axesP158 totalDomain) 4 [2] := by
  apply bound scopeP158 domainP158 (by decide) (by simp)
  exact on_grid scopeP158 domainP158
def cardP158 : Card 158 := ⟨(regular axesP158 totalDomain),4,[2],pageP158⟩

theorem pageP159 : Page (select 159) scope159 5 [1] := by
  apply bound scopeP159 domainP159 (by decide) (by simp)
  rw [routeP159]
  exact extraP159
def cardP159 : Card 159 := ⟨scope159,5,[1],pageP159⟩

theorem pageP160 : Page (select 160) (regular axesP160 totalDomain) 7 [6] := by
  apply bound scopeP160 domainP160 (by decide) (by simp)
  exact on_grid scopeP160 domainP160
def cardP160 : Card 160 := ⟨(regular axesP160 totalDomain),7,[6],pageP160⟩

theorem pageP161 : Page (select 161) (regular axesP161 totalDomain) 4 [2] := by
  apply bound scopeP161 domainP161 (by decide) (by simp)
  exact on_grid scopeP161 domainP161
def cardP161 : Card 161 := ⟨(regular axesP161 totalDomain),4,[2],pageP161⟩

theorem pageP162 : Page (select 162) (regular axesP162 totalDomain) 4 [3] := by
  apply bound scopeP162 domainP162 (by decide) (by simp)
  exact on_grid scopeP162 domainP162
def cardP162 : Card 162 := ⟨(regular axesP162 totalDomain),4,[3],pageP162⟩

end Ledger.Layout
