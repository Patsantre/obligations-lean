import Extended
import ScopeFaultCases

namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem pageP229 : Page (select 229) (regular axesP229 totalDomain) 5 [3] := by
  apply bound scopeP229 domainP229 (by decide) (by simp)
  exact on_grid scopeP229 domainP229
def cardP229 : Card 229 := ⟨(regular axesP229 totalDomain),5,[3],pageP229⟩

theorem pageP230 : Page (select 230) (broad axesP230 7 (fun _ => true) totalDomain) 4 [2] := by
  apply bound scopeP230 domainP230 (by decide) (by simp)
  rw [routeP230]
  exact fromP230
def cardP230 : Card 230 := ⟨(broad axesP230 7 (fun _ => true) totalDomain),4,[2],pageP230⟩

theorem pageP231 : Page (select 231) (regular axesP231 totalDomain) 4 [2] := by
  apply bound scopeP231 domainP231 (by decide) (by simp)
  exact on_grid scopeP231 domainP231
def cardP231 : Card 231 := ⟨(regular axesP231 totalDomain),4,[2],pageP231⟩

theorem pageP232 : Page (select 232) (regular axesP232 totalDomain) 3 [1] := by
  apply bound scopeP232 domainP232 (by decide) (by simp)
  exact on_grid scopeP232 domainP232
def cardP232 : Card 232 := ⟨(regular axesP232 totalDomain),3,[1],pageP232⟩

theorem pageP233 : Page (select 233) (regular axesP233 totalDomain) 3 [1] := by
  apply bound scopeP233 domainP233 (by decide) (by simp)
  exact on_grid scopeP233 domainP233
def cardP233 : Card 233 := ⟨(regular axesP233 totalDomain),3,[1],pageP233⟩

theorem pageP234 : Page (select 234) (regular axesP234 totalDomain) 3 [1] := by
  apply bound scopeP234 domainP234 (by decide) (by simp)
  exact on_grid scopeP234 domainP234
def cardP234 : Card 234 := ⟨(regular axesP234 totalDomain),3,[1],pageP234⟩

theorem pageP235 : Page (select 235) (regular axesP235 totalDomain) 3 [1] := by
  apply bound scopeP235 domainP235 (by decide) (by simp)
  exact on_grid scopeP235 domainP235
def cardP235 : Card 235 := ⟨(regular axesP235 totalDomain),3,[1],pageP235⟩

theorem pageP236 : Page (select 236) (regular axesP236 totalDomain) 3 [1] := by
  apply bound scopeP236 domainP236 (by decide) (by simp)
  exact on_grid scopeP236 domainP236
def cardP236 : Card 236 := ⟨(regular axesP236 totalDomain),3,[1],pageP236⟩

theorem pageP237 : Page (select 237) (regular axesP237 totalDomain) 3 [2] := by
  apply bound scopeP237 domainP237 (by decide) (by simp)
  exact on_grid scopeP237 domainP237
def cardP237 : Card 237 := ⟨(regular axesP237 totalDomain),3,[2],pageP237⟩

theorem pageP238 : Page (select 238) (regular axesP238 totalDomain) 4 [3] := by
  apply bound scopeP238 domainP238 (by decide) (by simp)
  exact on_grid scopeP238 domainP238
def cardP238 : Card 238 := ⟨(regular axesP238 totalDomain),4,[3],pageP238⟩

theorem pageP239 : Page (select 239) (regular axesP239 totalDomain) 4 [2] := by
  apply bound scopeP239 domainP239 (by decide) (by simp)
  exact on_grid scopeP239 domainP239
def cardP239 : Card 239 := ⟨(regular axesP239 totalDomain),4,[2],pageP239⟩

theorem pageP240 : Page (select 240) (regular axesP240 totalDomain) 3 [1] := by
  apply bound scopeP240 domainP240 (by decide) (by simp)
  exact on_grid scopeP240 domainP240
def cardP240 : Card 240 := ⟨(regular axesP240 totalDomain),3,[1],pageP240⟩

end Ledger.Layout
