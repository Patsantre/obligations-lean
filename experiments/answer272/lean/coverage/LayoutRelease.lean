import Extended
import ScopeRelease

namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem pageP262 : Page (select 262) (broad axesP262 10 (fun x => between 0 x 50000) totalDomain) 4 [1] := by
  apply bound scopeP262 domainP262 (by decide) (by simp)
  rw [routeP262]
  exact fromP262
def cardP262 : Card 262 := ⟨(broad axesP262 10 (fun x => between 0 x 50000) totalDomain),4,[1],pageP262⟩

theorem pageP263 : Page (select 263) (regular axesP263 totalDomain) 5 [2] := by
  apply bound scopeP263 domainP263 (by decide) (by simp)
  exact on_grid scopeP263 domainP263
def cardP263 : Card 263 := ⟨(regular axesP263 totalDomain),5,[2],pageP263⟩

theorem pageP264 : Page (select 264) (regular axesP264 totalDomain) 7 [5] := by
  apply bound scopeP264 domainP264 (by decide) (by simp)
  exact on_grid scopeP264 domainP264
def cardP264 : Card 264 := ⟨(regular axesP264 totalDomain),7,[5],pageP264⟩

theorem pageP265 : Page (select 265) (regular axesP265 totalDomain) 3 [2] := by
  apply bound scopeP265 domainP265 (by decide) (by simp)
  exact on_grid scopeP265 domainP265
def cardP265 : Card 265 := ⟨(regular axesP265 totalDomain),3,[2],pageP265⟩

theorem pageP266 : Page (select 266) (regular axesP266 totalDomain) 6 [4] := by
  apply bound scopeP266 domainP266 (by decide) (by simp)
  exact on_grid scopeP266 domainP266
def cardP266 : Card 266 := ⟨(regular axesP266 totalDomain),6,[4],pageP266⟩

theorem pageP267 : Page (select 267) (regular axesP267 totalDomain) 3 [1] := by
  apply bound scopeP267 domainP267 (by decide) (by simp)
  exact on_grid scopeP267 domainP267
def cardP267 : Card 267 := ⟨(regular axesP267 totalDomain),3,[1],pageP267⟩

theorem pageP268 : Page (select 268) (regular axesP268 totalDomain) 4 [2] := by
  apply bound scopeP268 domainP268 (by decide) (by simp)
  exact on_grid scopeP268 domainP268
def cardP268 : Card 268 := ⟨(regular axesP268 totalDomain),4,[2],pageP268⟩

theorem pageP269 : Page (select 269) (regular axesP269 totalDomain) 3 [1] := by
  apply bound scopeP269 domainP269 (by decide) (by simp)
  exact on_grid scopeP269 domainP269
def cardP269 : Card 269 := ⟨(regular axesP269 totalDomain),3,[1],pageP269⟩

theorem pageP270 : Page (select 270) (regular axesP270 totalDomain) 4 [3] := by
  apply bound scopeP270 domainP270 (by decide) (by simp)
  exact on_grid scopeP270 domainP270
def cardP270 : Card 270 := ⟨(regular axesP270 totalDomain),4,[3],pageP270⟩

theorem pageP271 : Page (select 271) (regular axesP271 totalDomain) 5 [3] := by
  apply bound scopeP271 domainP271 (by decide) (by simp)
  exact on_grid scopeP271 domainP271
def cardP271 : Card 271 := ⟨(regular axesP271 totalDomain),5,[3],pageP271⟩

theorem pageP272 : Page (select 272) (regular axesP272 totalDomain) 3 [1] := by
  apply bound scopeP272 domainP272 (by decide) (by simp)
  exact on_grid scopeP272 domainP272
def cardP272 : Card 272 := ⟨(regular axesP272 totalDomain),3,[1],pageP272⟩

end Ledger.Layout
