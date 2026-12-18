import Extended
import ScopeSuccessionCases

namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem pageP191 : Page (select 191) (regular axesP191 damagesDomain) 3 [2] := by
  apply bound scopeP191 domainP191 (by decide) (by simp)
  exact on_grid scopeP191 domainP191
def cardP191 : Card 191 := ⟨(regular axesP191 damagesDomain),3,[2],pageP191⟩

theorem pageP192 : Page (select 192) (regular axesP192 totalDomain) 4 [2] := by
  apply bound scopeP192 domainP192 (by decide) (by simp)
  exact on_grid scopeP192 domainP192
def cardP192 : Card 192 := ⟨(regular axesP192 totalDomain),4,[2],pageP192⟩

theorem pageP193 : Page (select 193) (regular axesP193 totalDomain) 5 [4] := by
  apply bound scopeP193 domainP193 (by decide) (by simp)
  exact on_grid scopeP193 domainP193
def cardP193 : Card 193 := ⟨(regular axesP193 totalDomain),5,[4],pageP193⟩

theorem pageP194 : Page (select 194) (regular axesP194 totalDomain) 3 [1] := by
  apply bound scopeP194 domainP194 (by decide) (by simp)
  exact on_grid scopeP194 domainP194
def cardP194 : Card 194 := ⟨(regular axesP194 totalDomain),3,[1],pageP194⟩

theorem pageP195 : Page (select 195) (regular axesP195 totalDomain) 4 [2] := by
  apply bound scopeP195 domainP195 (by decide) (by simp)
  exact on_grid scopeP195 domainP195
def cardP195 : Card 195 := ⟨(regular axesP195 totalDomain),4,[2],pageP195⟩

theorem pageP196 : Page (select 196) (regular axesP196 totalDomain) 2 [1] := by
  apply bound scopeP196 domainP196 (by decide) (by simp)
  exact on_grid scopeP196 domainP196
def cardP196 : Card 196 := ⟨(regular axesP196 totalDomain),2,[1],pageP196⟩

theorem pageP197 : Page (select 197) (regular axesP197 totalDomain) 3 [1] := by
  apply bound scopeP197 domainP197 (by decide) (by simp)
  exact on_grid scopeP197 domainP197
def cardP197 : Card 197 := ⟨(regular axesP197 totalDomain),3,[1],pageP197⟩

theorem pageP198 : Page (select 198) (regular axesP198 totalDomain) 4 [1] := by
  apply bound scopeP198 domainP198 (by decide) (by simp)
  exact on_grid scopeP198 domainP198
def cardP198 : Card 198 := ⟨(regular axesP198 totalDomain),4,[1],pageP198⟩

theorem pageP199 : Page (select 199) (regular axesP199 totalDomain) 4 [3] := by
  apply bound scopeP199 domainP199 (by decide) (by simp)
  exact on_grid scopeP199 domainP199
def cardP199 : Card 199 := ⟨(regular axesP199 totalDomain),4,[3],pageP199⟩

theorem pageP200 : Page (select 200) (regular axesP200 totalDomain) 3 [2] := by
  apply bound scopeP200 domainP200 (by decide) (by simp)
  exact on_grid scopeP200 domainP200
def cardP200 : Card 200 := ⟨(regular axesP200 totalDomain),3,[2],pageP200⟩

theorem pageP201 : Page (select 201) (broad axesP201 6 (fun _ => true) estateDomain) 4 [2] := by
  apply bound scopeP201 domainP201 (by decide) (by simp)
  rw [routeP201]
  exact fromP201
def cardP201 : Card 201 := ⟨(broad axesP201 6 (fun _ => true) estateDomain),4,[2],pageP201⟩

theorem pageP202 : Page (select 202) (regular axesP202 totalDomain) 4 [0] := by
  apply bound scopeP202 domainP202 (by decide) (by simp)
  exact on_grid scopeP202 domainP202
def cardP202 : Card 202 := ⟨(regular axesP202 totalDomain),4,[0],pageP202⟩

theorem pageP203 : Page (select 203) (regular axesP203 totalDomain) 7 [0] := by
  apply bound scopeP203 domainP203 (by decide) (by simp)
  exact on_grid scopeP203 domainP203
def cardP203 : Card 203 := ⟨(regular axesP203 totalDomain),7,[0],pageP203⟩

end Ledger.Layout
