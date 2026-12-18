import Extended
import ScopeAssignment

namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem pageP163 : Page (select 163) (regular axesP163 totalDomain) 4 [1] := by
  apply bound scopeP163 domainP163 (by decide) (by simp)
  exact on_grid scopeP163 domainP163
def cardP163 : Card 163 := ⟨(regular axesP163 totalDomain),4,[1],pageP163⟩

theorem pageP164 : Page (select 164) (regular axesP164 totalDomain) 4 [2] := by
  apply bound scopeP164 domainP164 (by decide) (by simp)
  exact on_grid scopeP164 domainP164
def cardP164 : Card 164 := ⟨(regular axesP164 totalDomain),4,[2],pageP164⟩

theorem pageP165 : Page (select 165) (regular axesP165 totalDomain) 4 [0] := by
  apply bound scopeP165 domainP165 (by decide) (by simp)
  exact on_grid scopeP165 domainP165
def cardP165 : Card 165 := ⟨(regular axesP165 totalDomain),4,[0],pageP165⟩

theorem pageP166 : Page (select 166) (regular axesP166 totalDomain) 5 [2] := by
  apply bound scopeP166 domainP166 (by decide) (by simp)
  exact on_grid scopeP166 domainP166
def cardP166 : Card 166 := ⟨(regular axesP166 totalDomain),5,[2],pageP166⟩

theorem pageP167 : Page (select 167) (regular axesP167 totalDomain) 3 [1] := by
  apply bound scopeP167 domainP167 (by decide) (by simp)
  exact on_grid scopeP167 domainP167
def cardP167 : Card 167 := ⟨(regular axesP167 totalDomain),3,[1],pageP167⟩

theorem pageP168 : Page (select 168) scope168 5 [1,2] := by
  apply bound scopeP168 domainP168 (by decide) (by simp)
  rw [routeP168]
  exact extraP168
def cardP168 : Card 168 := ⟨scope168,5,[1,2],pageP168⟩

theorem eitherP168 (v : Facts) (s t : Sheet) (a b : Nat)
    (ha : answer (select 168 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 1 ≠ some a ∨ r.get? 2 ≠ some b) :
    accepts (select 168 v) t = false := rejects pageP168 v s t a b ha bad

theorem pageP169 : Page (select 169) (regular axesP169 totalDomain) 4 [2] := by
  apply bound scopeP169 domainP169 (by decide) (by simp)
  exact on_grid scopeP169 domainP169
def cardP169 : Card 169 := ⟨(regular axesP169 totalDomain),4,[2],pageP169⟩

theorem pageP170 : Page (select 170) (regular axesP170 totalDomain) 3 [1] := by
  apply bound scopeP170 domainP170 (by decide) (by simp)
  exact on_grid scopeP170 domainP170
def cardP170 : Card 170 := ⟨(regular axesP170 totalDomain),3,[1],pageP170⟩

theorem pageP171 : Page (select 171) (regular axesP171 totalDomain) 9 [4] := by
  apply bound scopeP171 domainP171 (by decide) (by simp)
  exact on_grid scopeP171 domainP171
def cardP171 : Card 171 := ⟨(regular axesP171 totalDomain),9,[4],pageP171⟩

theorem pageP172 : Page (select 172) (regular axesP172 totalDomain) 4 [0] := by
  apply bound scopeP172 domainP172 (by decide) (by simp)
  exact on_grid scopeP172 domainP172
def cardP172 : Card 172 := ⟨(regular axesP172 totalDomain),4,[0],pageP172⟩

theorem pageP173 : Page (select 173) (regular axesP173 totalDomain) 5 [3] := by
  apply bound scopeP173 domainP173 (by decide) (by simp)
  exact on_grid scopeP173 domainP173
def cardP173 : Card 173 := ⟨(regular axesP173 totalDomain),5,[3],pageP173⟩

theorem pageP174 : Page (select 174) (regular axesP174 totalDomain) 4 [2] := by
  apply bound scopeP174 domainP174 (by decide) (by simp)
  exact on_grid scopeP174 domainP174
def cardP174 : Card 174 := ⟨(regular axesP174 totalDomain),4,[2],pageP174⟩

theorem pageP175 : Page (select 175) (regular axesP175 totalDomain) 4 [1] := by
  apply bound scopeP175 domainP175 (by decide) (by simp)
  exact on_grid scopeP175 domainP175
def cardP175 : Card 175 := ⟨(regular axesP175 totalDomain),4,[1],pageP175⟩

theorem pageP176 : Page (select 176) (regular axesP176 totalDomain) 7 [4] := by
  apply bound scopeP176 domainP176 (by decide) (by simp)
  exact on_grid scopeP176 domainP176
def cardP176 : Card 176 := ⟨(regular axesP176 totalDomain),7,[4],pageP176⟩

theorem pageP177 : Page (select 177) (regular axesP177 totalDomain) 9 [4] := by
  apply bound scopeP177 domainP177 (by decide) (by simp)
  exact on_grid scopeP177 domainP177
def cardP177 : Card 177 := ⟨(regular axesP177 totalDomain),9,[4],pageP177⟩

theorem pageP178 : Page (select 178) (regular axesP178 totalDomain) 5 [2] := by
  apply bound scopeP178 domainP178 (by decide) (by simp)
  exact on_grid scopeP178 domainP178
def cardP178 : Card 178 := ⟨(regular axesP178 totalDomain),5,[2],pageP178⟩

end Ledger.Layout
