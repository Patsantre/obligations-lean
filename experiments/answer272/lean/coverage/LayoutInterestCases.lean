import Extended
import ScopeInterestCases

namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem pageP217 : Page (select 217) (regular axesP217 totalDomain) 4 [3] := by
  apply bound scopeP217 domainP217 (by decide) (by simp)
  exact on_grid scopeP217 domainP217
def cardP217 : Card 217 := ⟨(regular axesP217 totalDomain),4,[3],pageP217⟩

theorem pageP218 : Page (select 218) (regular axesP218 totalDomain) 4 [3] := by
  apply bound scopeP218 domainP218 (by decide) (by simp)
  exact on_grid scopeP218 domainP218
def cardP218 : Card 218 := ⟨(regular axesP218 totalDomain),4,[3],pageP218⟩

theorem pageP219 : Page (select 219) scope219 3 [2] := by
  apply bound scopeP219 domainP219 (by decide) (by simp)
  rw [routeP219]
  exact extraP219
def cardP219 : Card 219 := ⟨scope219,3,[2],pageP219⟩

theorem pageP220 : Page (select 220) (regular axesP220 totalDomain) 4 [3] := by
  apply bound scopeP220 domainP220 (by decide) (by simp)
  exact on_grid scopeP220 domainP220
def cardP220 : Card 220 := ⟨(regular axesP220 totalDomain),4,[3],pageP220⟩

theorem pageP221 : Page (select 221) (regular axesP221 totalDomain) 4 [2] := by
  apply bound scopeP221 domainP221 (by decide) (by simp)
  exact on_grid scopeP221 domainP221
def cardP221 : Card 221 := ⟨(regular axesP221 totalDomain),4,[2],pageP221⟩

theorem pageP222 : Page (select 222) (regular axesP222 totalDomain) 4 [2] := by
  apply bound scopeP222 domainP222 (by decide) (by simp)
  exact on_grid scopeP222 domainP222
def cardP222 : Card 222 := ⟨(regular axesP222 totalDomain),4,[2],pageP222⟩

theorem pageP223 : Page (select 223) (regular axesP223 totalDomain) 3 [2] := by
  apply bound scopeP223 domainP223 (by decide) (by simp)
  exact on_grid scopeP223 domainP223
def cardP223 : Card 223 := ⟨(regular axesP223 totalDomain),3,[2],pageP223⟩

theorem pageP224 : Page (select 224) (regular axesP224 totalDomain) 4 [0,1] := by
  apply bound scopeP224 domainP224 (by decide) (by simp)
  exact on_grid scopeP224 domainP224
def cardP224 : Card 224 := ⟨(regular axesP224 totalDomain),4,[0,1],pageP224⟩

theorem eitherP224 (v : Facts) (s t : Sheet) (a b : Nat)
    (ha : answer (select 224 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 0 ≠ some a ∨ r.get? 1 ≠ some b) :
    accepts (select 224 v) t = false := rejects pageP224 v s t a b ha bad

theorem pageP225 : Page (select 225) (regular axesP225 intervalDomain) 4 [2] := by
  apply bound scopeP225 domainP225 (by decide) (by simp)
  exact on_grid scopeP225 domainP225
def cardP225 : Card 225 := ⟨(regular axesP225 intervalDomain),4,[2],pageP225⟩

theorem pageP226 : Page (select 226) (regular axesP226 totalDomain) 5 [3] := by
  apply bound scopeP226 domainP226 (by decide) (by simp)
  exact on_grid scopeP226 domainP226
def cardP226 : Card 226 := ⟨(regular axesP226 totalDomain),5,[3],pageP226⟩

theorem pageP227 : Page (select 227) (regular axesP227 totalDomain) 4 [2] := by
  apply bound scopeP227 domainP227 (by decide) (by simp)
  exact on_grid scopeP227 domainP227
def cardP227 : Card 227 := ⟨(regular axesP227 totalDomain),4,[2],pageP227⟩

theorem pageP228 : Page (select 228) (regular axesP228 totalDomain) 4 [3] := by
  apply bound scopeP228 domainP228 (by decide) (by simp)
  exact on_grid scopeP228 domainP228
def cardP228 : Card 228 := ⟨(regular axesP228 totalDomain),4,[3],pageP228⟩

end Ledger.Layout
