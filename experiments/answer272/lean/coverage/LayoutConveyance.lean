import Extended
import ScopeConveyance

namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem pageP179 : Page (select 179) (regular axesP179 abuseDomain) 4 [3] := by
  apply bound scopeP179 domainP179 (by decide) (by simp)
  exact on_grid scopeP179 domainP179
def cardP179 : Card 179 := ⟨(regular axesP179 abuseDomain),4,[3],pageP179⟩

theorem pageP180 : Page (select 180) (regular axesP180 totalDomain) 4 [1] := by
  apply bound scopeP180 domainP180 (by decide) (by simp)
  exact on_grid scopeP180 domainP180
def cardP180 : Card 180 := ⟨(regular axesP180 totalDomain),4,[1],pageP180⟩

theorem pageP181 : Page (select 181) (regular axesP181 totalDomain) 6 [4] := by
  apply bound scopeP181 domainP181 (by decide) (by simp)
  exact on_grid scopeP181 domainP181
def cardP181 : Card 181 := ⟨(regular axesP181 totalDomain),6,[4],pageP181⟩

theorem pageP182 : Page (select 182) (regular axesP182 intervalDomain) 4 [2] := by
  apply bound scopeP182 domainP182 (by decide) (by simp)
  exact on_grid scopeP182 domainP182
def cardP182 : Card 182 := ⟨(regular axesP182 intervalDomain),4,[2],pageP182⟩

theorem pageP183 : Page (select 183) (regular axesP183 totalDomain) 4 [1] := by
  apply bound scopeP183 domainP183 (by decide) (by simp)
  exact on_grid scopeP183 domainP183
def cardP183 : Card 183 := ⟨(regular axesP183 totalDomain),4,[1],pageP183⟩

theorem pageP184 : Page (select 184) (regular axesP184 totalDomain) 4 [2] := by
  apply bound scopeP184 domainP184 (by decide) (by simp)
  exact on_grid scopeP184 domainP184
def cardP184 : Card 184 := ⟨(regular axesP184 totalDomain),4,[2],pageP184⟩

theorem pageP185 : Page (select 185) (regular axesP185 totalDomain) 3 [2] := by
  apply bound scopeP185 domainP185 (by decide) (by simp)
  exact on_grid scopeP185 domainP185
def cardP185 : Card 185 := ⟨(regular axesP185 totalDomain),3,[2],pageP185⟩

theorem pageP186 : Page (select 186) (broad axesP186 6 (fun _ => true) totalDomain) 5 [1] := by
  apply bound scopeP186 domainP186 (by decide) (by simp)
  rw [routeP186]
  exact fromP186
def cardP186 : Card 186 := ⟨(broad axesP186 6 (fun _ => true) totalDomain),5,[1],pageP186⟩

theorem pageP187 : Page (select 187) (regular axesP187 totalDomain) 4 [2] := by
  apply bound scopeP187 domainP187 (by decide) (by simp)
  exact on_grid scopeP187 domainP187
def cardP187 : Card 187 := ⟨(regular axesP187 totalDomain),4,[2],pageP187⟩

theorem pageP188 : Page (select 188) (regular axesP188 totalDomain) 5 [0,1] := by
  apply bound scopeP188 domainP188 (by decide) (by simp)
  exact on_grid scopeP188 domainP188
def cardP188 : Card 188 := ⟨(regular axesP188 totalDomain),5,[0,1],pageP188⟩

theorem eitherP188 (v : Facts) (s t : Sheet) (a b : Nat)
    (ha : answer (select 188 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 0 ≠ some a ∨ r.get? 1 ≠ some b) :
    accepts (select 188 v) t = false := rejects pageP188 v s t a b ha bad

theorem pageP189 : Page (select 189) (regular axesP189 totalDomain) 5 [1] := by
  apply bound scopeP189 domainP189 (by decide) (by simp)
  exact on_grid scopeP189 domainP189
def cardP189 : Card 189 := ⟨(regular axesP189 totalDomain),5,[1],pageP189⟩

theorem pageP190 : Page (select 190) (regular axesP190 totalDomain) 4 [3] := by
  apply bound scopeP190 domainP190 (by decide) (by simp)
  exact on_grid scopeP190 domainP190
def cardP190 : Card 190 := ⟨(regular axesP190 totalDomain),4,[3],pageP190⟩

end Ledger.Layout
