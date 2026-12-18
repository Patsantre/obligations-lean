import Extended
import ScopeSureties

namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem pageP098 : Page (select 98) (regular axesP098 totalDomain) 3 [0] := by
  apply bound scopeP098 domainP098 (by decide) (by simp)
  exact on_grid scopeP098 domainP098
def cardP098 : Card 98 := ⟨(regular axesP098 totalDomain),3,[0],pageP098⟩

theorem pageP099 : Page (select 99) (regular axesP099 totalDomain) 3 [1] := by
  apply bound scopeP099 domainP099 (by decide) (by simp)
  exact on_grid scopeP099 domainP099
def cardP099 : Card 99 := ⟨(regular axesP099 totalDomain),3,[1],pageP099⟩

theorem pageP100 : Page (select 100) (regular axesP100 totalDomain) 4 [2] := by
  apply bound scopeP100 domainP100 (by decide) (by simp)
  exact on_grid scopeP100 domainP100
def cardP100 : Card 100 := ⟨(regular axesP100 totalDomain),4,[2],pageP100⟩

theorem pageP101 : Page (select 101) (regular axesP101 totalDomain) 5 [2] := by
  apply bound scopeP101 domainP101 (by decide) (by simp)
  exact on_grid scopeP101 domainP101
def cardP101 : Card 101 := ⟨(regular axesP101 totalDomain),5,[2],pageP101⟩

theorem pageP102 : Page (select 102) (regular axesP102 totalDomain) 3 [0] := by
  apply bound scopeP102 domainP102 (by decide) (by simp)
  exact on_grid scopeP102 domainP102
def cardP102 : Card 102 := ⟨(regular axesP102 totalDomain),3,[0],pageP102⟩

theorem pageP103 : Page (select 103) (regular axesP103 totalDomain) 3 [1] := by
  apply bound scopeP103 domainP103 (by decide) (by simp)
  exact on_grid scopeP103 domainP103
def cardP103 : Card 103 := ⟨(regular axesP103 totalDomain),3,[1],pageP103⟩

theorem pageP104 : Page (select 104) (broad axesP104 6 (fun x => between 0 x 4) totalDomain) 3 [2] := by
  apply bound scopeP104 domainP104 (by decide) (by simp)
  rw [routeP104]
  exact fromP104
def cardP104 : Card 104 := ⟨(broad axesP104 6 (fun x => between 0 x 4) totalDomain),3,[2],pageP104⟩

theorem pageP105 : Page (select 105) (regular axesP105 totalDomain) 3 [1] := by
  apply bound scopeP105 domainP105 (by decide) (by simp)
  exact on_grid scopeP105 domainP105
def cardP105 : Card 105 := ⟨(regular axesP105 totalDomain),3,[1],pageP105⟩

theorem pageP106 : Page (select 106) (regular axesP106 totalDomain) 6 [1] := by
  apply bound scopeP106 domainP106 (by decide) (by simp)
  exact on_grid scopeP106 domainP106
def cardP106 : Card 106 := ⟨(regular axesP106 totalDomain),6,[1],pageP106⟩

theorem pageP107 : Page (select 107) (regular axesP107 totalDomain) 3 [1] := by
  apply bound scopeP107 domainP107 (by decide) (by simp)
  exact on_grid scopeP107 domainP107
def cardP107 : Card 107 := ⟨(regular axesP107 totalDomain),3,[1],pageP107⟩

theorem pageP108 : Page (select 108) (regular axesP108 totalDomain) 3 [0] := by
  apply bound scopeP108 domainP108 (by decide) (by simp)
  exact on_grid scopeP108 domainP108
def cardP108 : Card 108 := ⟨(regular axesP108 totalDomain),3,[0],pageP108⟩

theorem pageP109 : Page (select 109) (regular axesP109 recourseDomain) 3 [0] := by
  apply bound scopeP109 domainP109 (by decide) (by simp)
  exact on_grid scopeP109 domainP109
def cardP109 : Card 109 := ⟨(regular axesP109 recourseDomain),3,[0],pageP109⟩

theorem pageP110 : Page (select 110) (regular axesP110 totalDomain) 3 [1] := by
  apply bound scopeP110 domainP110 (by decide) (by simp)
  exact on_grid scopeP110 domainP110
def cardP110 : Card 110 := ⟨(regular axesP110 totalDomain),3,[1],pageP110⟩

theorem pageP111 : Page (select 111) (regular axesP111 totalDomain) 4 [0,1] := by
  apply bound scopeP111 domainP111 (by decide) (by simp)
  exact on_grid scopeP111 domainP111
def cardP111 : Card 111 := ⟨(regular axesP111 totalDomain),4,[0,1],pageP111⟩

theorem eitherP111 (v : Facts) (s t : Sheet) (a b : Nat)
    (ha : answer (select 111 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 0 ≠ some a ∨ r.get? 1 ≠ some b) :
    accepts (select 111 v) t = false := rejects pageP111 v s t a b ha bad

end Ledger.Layout
