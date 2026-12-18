import Extended
import ScopeTender

namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem pageP025 : Page (select 25) (regular axesP025 totalDomain) 3 [2] := by
  apply bound scopeP025 domainP025 (by decide) (by simp)
  exact on_grid scopeP025 domainP025
def cardP025 : Card 25 := ⟨(regular axesP025 totalDomain),3,[2],pageP025⟩

theorem pageP026 : Page (select 26) (regular axesP026 totalDomain) 3 [0] := by
  apply bound scopeP026 domainP026 (by decide) (by simp)
  exact on_grid scopeP026 domainP026
def cardP026 : Card 26 := ⟨(regular axesP026 totalDomain),3,[0],pageP026⟩

theorem pageP027 : Page (select 27) (regular axesP027 totalDomain) 3 [0] := by
  apply bound scopeP027 domainP027 (by decide) (by simp)
  exact on_grid scopeP027 domainP027
def cardP027 : Card 27 := ⟨(regular axesP027 totalDomain),3,[0],pageP027⟩

theorem pageP028 : Page (select 28) (regular axesP028 totalDomain) 3 [0] := by
  apply bound scopeP028 domainP028 (by decide) (by simp)
  exact on_grid scopeP028 domainP028
def cardP028 : Card 28 := ⟨(regular axesP028 totalDomain),3,[0],pageP028⟩

theorem pageP029 : Page (select 29) (regular axesP029 totalDomain) 5 [1] := by
  apply bound scopeP029 domainP029 (by decide) (by simp)
  exact on_grid scopeP029 domainP029
def cardP029 : Card 29 := ⟨(regular axesP029 totalDomain),5,[1],pageP029⟩

theorem pageP030 : Page (select 30) (broad axesP030 6 (fun _ => true) totalDomain) 5 [2] := by
  apply bound scopeP030 domainP030 (by decide) (by simp)
  rw [routeP030]
  exact fromP030
def cardP030 : Card 30 := ⟨(broad axesP030 6 (fun _ => true) totalDomain),5,[2],pageP030⟩

theorem pageP031 : Page (select 31) (regular axesP031 totalDomain) 3 [0,1] := by
  apply bound scopeP031 domainP031 (by decide) (by simp)
  exact on_grid scopeP031 domainP031
def cardP031 : Card 31 := ⟨(regular axesP031 totalDomain),3,[0,1],pageP031⟩

theorem eitherP031 (v : Facts) (s t : Sheet) (a b : Nat)
    (ha : answer (select 31 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 0 ≠ some a ∨ r.get? 1 ≠ some b) :
    accepts (select 31 v) t = false := rejects pageP031 v s t a b ha bad

theorem pageP032 : Page (select 32) (regular axesP032 totalDomain) 4 [2] := by
  apply bound scopeP032 domainP032 (by decide) (by simp)
  exact on_grid scopeP032 domainP032
def cardP032 : Card 32 := ⟨(regular axesP032 totalDomain),4,[2],pageP032⟩

theorem pageP033 : Page (select 33) (regular axesP033 totalDomain) 3 [2] := by
  apply bound scopeP033 domainP033 (by decide) (by simp)
  exact on_grid scopeP033 domainP033
def cardP033 : Card 33 := ⟨(regular axesP033 totalDomain),3,[2],pageP033⟩

theorem pageP034 : Page (select 34) (regular axesP034 totalDomain) 5 [2] := by
  apply bound scopeP034 domainP034 (by decide) (by simp)
  exact on_grid scopeP034 domainP034
def cardP034 : Card 34 := ⟨(regular axesP034 totalDomain),5,[2],pageP034⟩

end Ledger.Layout
