import Extended
import ScopeReview

namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem pageP133 : Page (select 133) (regular axesP133 totalDomain) 4 [2,3] := by
  apply bound scopeP133 domainP133 (by decide) (by simp)
  exact on_grid scopeP133 domainP133
def cardP133 : Card 133 := ⟨(regular axesP133 totalDomain),4,[2,3],pageP133⟩

theorem eitherP133 (v : Facts) (s t : Sheet) (a b : Nat)
    (ha : answer (select 133 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 2 ≠ some a ∨ r.get? 3 ≠ some b) :
    accepts (select 133 v) t = false := rejects pageP133 v s t a b ha bad

theorem pageP134 : Page (select 134) (regular axesP134 totalDomain) 2 [1] := by
  apply bound scopeP134 domainP134 (by decide) (by simp)
  exact on_grid scopeP134 domainP134
def cardP134 : Card 134 := ⟨(regular axesP134 totalDomain),2,[1],pageP134⟩

theorem pageP135 : Page (select 135) (regular axesP135 totalDomain) 3 [0] := by
  apply bound scopeP135 domainP135 (by decide) (by simp)
  exact on_grid scopeP135 domainP135
def cardP135 : Card 135 := ⟨(regular axesP135 totalDomain),3,[0],pageP135⟩

theorem pageP136 : Page (select 136) (regular axesP136 totalDomain) 3 [0] := by
  apply bound scopeP136 domainP136 (by decide) (by simp)
  exact on_grid scopeP136 domainP136
def cardP136 : Card 136 := ⟨(regular axesP136 totalDomain),3,[0],pageP136⟩

theorem pageP137 : Page (select 137) (broad axesP137 7 (fun _ => true) totalDomain) 4 [2] := by
  apply bound scopeP137 domainP137 (by decide) (by simp)
  rw [routeP137]
  exact fromP137
def cardP137 : Card 137 := ⟨(broad axesP137 7 (fun _ => true) totalDomain),4,[2],pageP137⟩

theorem pageP138 : Page (select 138) (regular axesP138 totalDomain) 4 [3] := by
  apply bound scopeP138 domainP138 (by decide) (by simp)
  exact on_grid scopeP138 domainP138
def cardP138 : Card 138 := ⟨(regular axesP138 totalDomain),4,[3],pageP138⟩

theorem pageP139 : Page (select 139) (regular axesP139 totalDomain) 5 [0] := by
  apply bound scopeP139 domainP139 (by decide) (by simp)
  exact on_grid scopeP139 domainP139
def cardP139 : Card 139 := ⟨(regular axesP139 totalDomain),5,[0],pageP139⟩

theorem pageP140 : Page (select 140) (regular axesP140 refusalDomain) 4 [0,3] := by
  apply bound scopeP140 domainP140 (by decide) (by simp)
  exact on_grid scopeP140 domainP140
def cardP140 : Card 140 := ⟨(regular axesP140 refusalDomain),4,[0,3],pageP140⟩

theorem eitherP140 (v : Facts) (s t : Sheet) (a b : Nat)
    (ha : answer (select 140 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 0 ≠ some a ∨ r.get? 3 ≠ some b) :
    accepts (select 140 v) t = false := rejects pageP140 v s t a b ha bad

theorem pageP141 : Page (select 141) (regular axesP141 totalDomain) 3 [2] := by
  apply bound scopeP141 domainP141 (by decide) (by simp)
  exact on_grid scopeP141 domainP141
def cardP141 : Card 141 := ⟨(regular axesP141 totalDomain),3,[2],pageP141⟩

theorem pageP142 : Page (select 142) (regular axesP142 totalDomain) 4 [1] := by
  apply bound scopeP142 domainP142 (by decide) (by simp)
  exact on_grid scopeP142 domainP142
def cardP142 : Card 142 := ⟨(regular axesP142 totalDomain),4,[1],pageP142⟩

end Ledger.Layout
