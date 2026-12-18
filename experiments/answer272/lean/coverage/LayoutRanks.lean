import Extended
import ScopeRanks

namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem pageP015 : Page (select 15) (regular axesP015 totalDomain) 4 [3] := by
  apply bound scopeP015 domainP015 (by decide) (by simp)
  exact on_grid scopeP015 domainP015
def cardP015 : Card 15 := ⟨(regular axesP015 totalDomain),4,[3],pageP015⟩

theorem pageP016 : Page (select 16) (regular axesP016 totalDomain) 4 [1] := by
  apply bound scopeP016 domainP016 (by decide) (by simp)
  exact on_grid scopeP016 domainP016
def cardP016 : Card 16 := ⟨(regular axesP016 totalDomain),4,[1],pageP016⟩

theorem pageP017 : Page (select 17) (regular axesP017 totalDomain) 4 [2] := by
  apply bound scopeP017 domainP017 (by decide) (by simp)
  exact on_grid scopeP017 domainP017
def cardP017 : Card 17 := ⟨(regular axesP017 totalDomain),4,[2],pageP017⟩

theorem pageP018 : Page (select 18) (regular axesP018 totalDomain) 3 [2] := by
  apply bound scopeP018 domainP018 (by decide) (by simp)
  exact on_grid scopeP018 domainP018
def cardP018 : Card 18 := ⟨(regular axesP018 totalDomain),3,[2],pageP018⟩

theorem pageP019 : Page (select 19) (broad axesP019 9 (fun _ => true) totalDomain) 5 [2] := by
  apply bound scopeP019 domainP019 (by decide) (by simp)
  rw [routeP019]
  exact fromP019
def cardP019 : Card 19 := ⟨(broad axesP019 9 (fun _ => true) totalDomain),5,[2],pageP019⟩

theorem pageP020 : Page (select 20) (regular axesP020 totalDomain) 3 [2] := by
  apply bound scopeP020 domainP020 (by decide) (by simp)
  exact on_grid scopeP020 domainP020
def cardP020 : Card 20 := ⟨(regular axesP020 totalDomain),3,[2],pageP020⟩

theorem pageP021 : Page (select 21) (regular axesP021 totalDomain) 3 [2] := by
  apply bound scopeP021 domainP021 (by decide) (by simp)
  exact on_grid scopeP021 domainP021
def cardP021 : Card 21 := ⟨(regular axesP021 totalDomain),3,[2],pageP021⟩

theorem pageP022 : Page (select 22) (regular axesP022 totalDomain) 5 [2] := by
  apply bound scopeP022 domainP022 (by decide) (by simp)
  exact on_grid scopeP022 domainP022
def cardP022 : Card 22 := ⟨(regular axesP022 totalDomain),5,[2],pageP022⟩

theorem pageP023 : Page (select 23) (regular axesP023 totalDomain) 4 [3] := by
  apply bound scopeP023 domainP023 (by decide) (by simp)
  exact on_grid scopeP023 domainP023
def cardP023 : Card 23 := ⟨(regular axesP023 totalDomain),4,[3],pageP023⟩

theorem pageP024 : Page (select 24) (regular axesP024 totalDomain) 4 [1] := by
  apply bound scopeP024 domainP024 (by decide) (by simp)
  exact on_grid scopeP024 domainP024
def cardP024 : Card 24 := ⟨(regular axesP024 totalDomain),4,[1],pageP024⟩

end Ledger.Layout
