import Extended
import ScopeIntervals

namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem pageP241 : Page (select 241) (regular axesP241 totalDomain) 3 [0] := by
  apply bound scopeP241 domainP241 (by decide) (by simp)
  exact on_grid scopeP241 domainP241
def cardP241 : Card 241 := ⟨(regular axesP241 totalDomain),3,[0],pageP241⟩

theorem pageP242 : Page (select 242) (regular axesP242 totalDomain) 3 [1] := by
  apply bound scopeP242 domainP242 (by decide) (by simp)
  exact on_grid scopeP242 domainP242
def cardP242 : Card 242 := ⟨(regular axesP242 totalDomain),3,[1],pageP242⟩

theorem pageP243 : Page (select 243) (regular axesP243 intervalDomain) 3 [2] := by
  apply bound scopeP243 domainP243 (by decide) (by simp)
  exact on_grid scopeP243 domainP243
def cardP243 : Card 243 := ⟨(regular axesP243 intervalDomain),3,[2],pageP243⟩

theorem pageP244 : Page (select 244) (regular axesP244 totalDomain) 4 [1] := by
  apply bound scopeP244 domainP244 (by decide) (by simp)
  exact on_grid scopeP244 domainP244
def cardP244 : Card 244 := ⟨(regular axesP244 totalDomain),4,[1],pageP244⟩

theorem pageP245 : Page (select 245) (regular axesP245 totalDomain) 3 [0] := by
  apply bound scopeP245 domainP245 (by decide) (by simp)
  exact on_grid scopeP245 domainP245
def cardP245 : Card 245 := ⟨(regular axesP245 totalDomain),3,[0],pageP245⟩

theorem pageP246 : Page (select 246) (broad axesP246 7 (atMost 1) totalDomain) 2 [1] := by
  apply bound scopeP246 domainP246 (by decide) (by simp)
  rw [routeP246]
  exact fromP246
def cardP246 : Card 246 := ⟨(broad axesP246 7 (atMost 1) totalDomain),2,[1],pageP246⟩

theorem pageP247 : Page (select 247) (regular axesP247 awardDomain) 4 [0] := by
  apply bound scopeP247 domainP247 (by decide) (by simp)
  exact on_grid scopeP247 domainP247
def cardP247 : Card 247 := ⟨(regular axesP247 awardDomain),4,[0],pageP247⟩

theorem pageP248 : Page (select 248) (regular axesP248 totalDomain) 3 [2] := by
  apply bound scopeP248 domainP248 (by decide) (by simp)
  exact on_grid scopeP248 domainP248
def cardP248 : Card 248 := ⟨(regular axesP248 totalDomain),3,[2],pageP248⟩

theorem pageP249 : Page (select 249) (regular axesP249 totalDomain) 4 [2] := by
  apply bound scopeP249 domainP249 (by decide) (by simp)
  exact on_grid scopeP249 domainP249
def cardP249 : Card 249 := ⟨(regular axesP249 totalDomain),4,[2],pageP249⟩

theorem pageP250 : Page (select 250) (regular axesP250 totalDomain) 3 [2] := by
  apply bound scopeP250 domainP250 (by decide) (by simp)
  exact on_grid scopeP250 domainP250
def cardP250 : Card 250 := ⟨(regular axesP250 totalDomain),3,[2],pageP250⟩

end Ledger.Layout
