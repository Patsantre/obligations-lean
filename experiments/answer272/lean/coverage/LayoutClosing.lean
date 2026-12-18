import Extended
import ScopeClosing

namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem pageP251 : Page (select 251) (regular axesP251 totalDomain) 3 [2] := by
  apply bound scopeP251 domainP251 (by decide) (by simp)
  exact on_grid scopeP251 domainP251
def cardP251 : Card 251 := ⟨(regular axesP251 totalDomain),3,[2],pageP251⟩

theorem pageP252 : Page (select 252) (regular axesP252 totalDomain) 4 [3] := by
  apply bound scopeP252 domainP252 (by decide) (by simp)
  exact on_grid scopeP252 domainP252
def cardP252 : Card 252 := ⟨(regular axesP252 totalDomain),4,[3],pageP252⟩

theorem pageP253 : Page (select 253) (regular axesP253 totalDomain) 3 [2] := by
  apply bound scopeP253 domainP253 (by decide) (by simp)
  exact on_grid scopeP253 domainP253
def cardP253 : Card 253 := ⟨(regular axesP253 totalDomain),3,[2],pageP253⟩

theorem pageP254 : Page (select 254) (regular axesP254 totalDomain) 4 [2] := by
  apply bound scopeP254 domainP254 (by decide) (by simp)
  exact on_grid scopeP254 domainP254
def cardP254 : Card 254 := ⟨(regular axesP254 totalDomain),4,[2],pageP254⟩

theorem pageP255 : Page (select 255) (regular axesP255 totalDomain) 4 [1,2] := by
  apply bound scopeP255 domainP255 (by decide) (by simp)
  exact on_grid scopeP255 domainP255
def cardP255 : Card 255 := ⟨(regular axesP255 totalDomain),4,[1,2],pageP255⟩

theorem eitherP255 (v : Facts) (s t : Sheet) (a b : Nat)
    (ha : answer (select 255 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 1 ≠ some a ∨ r.get? 2 ≠ some b) :
    accepts (select 255 v) t = false := rejects pageP255 v s t a b ha bad

theorem pageP256 : Page (select 256) (regular axesP256 totalDomain) 5 [4] := by
  apply bound scopeP256 domainP256 (by decide) (by simp)
  exact on_grid scopeP256 domainP256
def cardP256 : Card 256 := ⟨(regular axesP256 totalDomain),5,[4],pageP256⟩

theorem pageP257 : Page (select 257) (regular axesP257 totalDomain) 9 [2] := by
  apply bound scopeP257 domainP257 (by decide) (by simp)
  exact on_grid scopeP257 domainP257
def cardP257 : Card 257 := ⟨(regular axesP257 totalDomain),9,[2],pageP257⟩

theorem pageP258 : Page (select 258) (regular axesP258 totalDomain) 4 [3] := by
  apply bound scopeP258 domainP258 (by decide) (by simp)
  exact on_grid scopeP258 domainP258
def cardP258 : Card 258 := ⟨(regular axesP258 totalDomain),4,[3],pageP258⟩

theorem pageP259 : Page (select 259) scope259 9 [4] := by
  apply bound scopeP259 domainP259 (by decide) (by simp)
  rw [routeP259]
  exact extraP259
def cardP259 : Card 259 := ⟨scope259,9,[4],pageP259⟩

theorem pageP260 : Page (select 260) scope260 4 [2] := by
  apply bound scopeP260 domainP260 (by decide) (by simp)
  rw [routeP260]
  exact extraP260
def cardP260 : Card 260 := ⟨scope260,4,[2],pageP260⟩

theorem pageP261 : Page (select 261) (regular axesP261 totalDomain) 6 [3] := by
  apply bound scopeP261 domainP261 (by decide) (by simp)
  exact on_grid scopeP261 domainP261
def cardP261 : Card 261 := ⟨(regular axesP261 totalDomain),6,[3],pageP261⟩

end Ledger.Layout
