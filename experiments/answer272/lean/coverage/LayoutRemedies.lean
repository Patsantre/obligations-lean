import Extended
import ScopeRemedies

namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem pageP204 : Page (select 204) (regular axesP204 totalDomain) 4 [2] := by
  apply bound scopeP204 domainP204 (by decide) (by simp)
  exact on_grid scopeP204 domainP204
def cardP204 : Card 204 := ⟨(regular axesP204 totalDomain),4,[2],pageP204⟩

theorem pageP205 : Page (select 205) (regular axesP205 totalDomain) 5 [3] := by
  apply bound scopeP205 domainP205 (by decide) (by simp)
  exact on_grid scopeP205 domainP205
def cardP205 : Card 205 := ⟨(regular axesP205 totalDomain),5,[3],pageP205⟩

theorem pageP206 : Page (select 206) (regular axesP206 totalDomain) 4 [3] := by
  apply bound scopeP206 domainP206 (by decide) (by simp)
  exact on_grid scopeP206 domainP206
def cardP206 : Card 206 := ⟨(regular axesP206 totalDomain),4,[3],pageP206⟩

theorem pageP207 : Page (select 207) (regular axesP207 totalDomain) 3 [1] := by
  apply bound scopeP207 domainP207 (by decide) (by simp)
  exact on_grid scopeP207 domainP207
def cardP207 : Card 207 := ⟨(regular axesP207 totalDomain),3,[1],pageP207⟩

theorem pageP208 : Page (select 208) (regular axesP208 totalDomain) 3 [1] := by
  apply bound scopeP208 domainP208 (by decide) (by simp)
  exact on_grid scopeP208 domainP208
def cardP208 : Card 208 := ⟨(regular axesP208 totalDomain),3,[1],pageP208⟩

theorem pageP209 : Page (select 209) (regular axesP209 knowledgeDomain) 4 [0] := by
  apply bound scopeP209 domainP209 (by decide) (by simp)
  exact on_grid scopeP209 domainP209
def cardP209 : Card 209 := ⟨(regular axesP209 knowledgeDomain),4,[0],pageP209⟩

theorem pageP210 : Page (select 210) (regular axesP210 totalDomain) 3 [2] := by
  apply bound scopeP210 domainP210 (by decide) (by simp)
  exact on_grid scopeP210 domainP210
def cardP210 : Card 210 := ⟨(regular axesP210 totalDomain),3,[2],pageP210⟩

theorem pageP211 : Page (select 211) (regular axesP211 totalDomain) 4 [3] := by
  apply bound scopeP211 domainP211 (by decide) (by simp)
  exact on_grid scopeP211 domainP211
def cardP211 : Card 211 := ⟨(regular axesP211 totalDomain),4,[3],pageP211⟩

theorem pageP212 : Page (select 212) (regular axesP212 totalDomain) 3 [1] := by
  apply bound scopeP212 domainP212 (by decide) (by simp)
  exact on_grid scopeP212 domainP212
def cardP212 : Card 212 := ⟨(regular axesP212 totalDomain),3,[1],pageP212⟩

theorem pageP213 : Page (select 213) (regular axesP213 totalDomain) 5 [3] := by
  apply bound scopeP213 domainP213 (by decide) (by simp)
  exact on_grid scopeP213 domainP213
def cardP213 : Card 213 := ⟨(regular axesP213 totalDomain),5,[3],pageP213⟩

theorem pageP214 : Page (select 214) (broad axesP214 8 (fun _ => true) totalDomain) 3 [2] := by
  apply bound scopeP214 domainP214 (by decide) (by simp)
  rw [routeP214]
  exact fromP214
def cardP214 : Card 214 := ⟨(broad axesP214 8 (fun _ => true) totalDomain),3,[2],pageP214⟩

theorem pageP215 : Page (select 215) (regular axesP215 totalDomain) 4 [1] := by
  apply bound scopeP215 domainP215 (by decide) (by simp)
  exact on_grid scopeP215 domainP215
def cardP215 : Card 215 := ⟨(regular axesP215 totalDomain),4,[1],pageP215⟩

theorem pageP216 : Page (select 216) (regular axesP216 totalDomain) 3 [1] := by
  apply bound scopeP216 domainP216 (by decide) (by simp)
  exact on_grid scopeP216 domainP216
def cardP216 : Card 216 := ⟨(regular axesP216 totalDomain),3,[1],pageP216⟩

end Ledger.Layout
