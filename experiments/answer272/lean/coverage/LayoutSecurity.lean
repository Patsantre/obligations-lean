import Extended
import ScopeSecurity

namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem pageP083 : Page (select 83) (regular axesP083 totalDomain) 4 [3] := by
  apply bound scopeP083 domainP083 (by decide) (by simp)
  exact on_grid scopeP083 domainP083
def cardP083 : Card 83 := ⟨(regular axesP083 totalDomain),4,[3],pageP083⟩

theorem pageP084 : Page (select 84) (regular axesP084 totalDomain) 4 [3] := by
  apply bound scopeP084 domainP084 (by decide) (by simp)
  exact on_grid scopeP084 domainP084
def cardP084 : Card 84 := ⟨(regular axesP084 totalDomain),4,[3],pageP084⟩

theorem pageP085 : Page (select 85) (regular axesP085 totalDomain) 4 [3] := by
  apply bound scopeP085 domainP085 (by decide) (by simp)
  exact on_grid scopeP085 domainP085
def cardP085 : Card 85 := ⟨(regular axesP085 totalDomain),4,[3],pageP085⟩

theorem pageP086 : Page (select 86) (regular axesP086 totalDomain) 4 [0] := by
  apply bound scopeP086 domainP086 (by decide) (by simp)
  exact on_grid scopeP086 domainP086
def cardP086 : Card 86 := ⟨(regular axesP086 totalDomain),4,[0],pageP086⟩

theorem pageP087 : Page (select 87) (regular axesP087 totalDomain) 3 [0] := by
  apply bound scopeP087 domainP087 (by decide) (by simp)
  exact on_grid scopeP087 domainP087
def cardP087 : Card 87 := ⟨(regular axesP087 totalDomain),3,[0],pageP087⟩

theorem pageP088 : Page (select 88) (regular axesP088 totalDomain) 3 [1] := by
  apply bound scopeP088 domainP088 (by decide) (by simp)
  exact on_grid scopeP088 domainP088
def cardP088 : Card 88 := ⟨(regular axesP088 totalDomain),3,[1],pageP088⟩

theorem pageP089 : Page (select 89) (regular axesP089 totalDomain) 3 [0] := by
  apply bound scopeP089 domainP089 (by decide) (by simp)
  exact on_grid scopeP089 domainP089
def cardP089 : Card 89 := ⟨(regular axesP089 totalDomain),3,[0],pageP089⟩

theorem pageP090 : Page (select 90) (regular axesP090 totalDomain) 3 [2] := by
  apply bound scopeP090 domainP090 (by decide) (by simp)
  exact on_grid scopeP090 domainP090
def cardP090 : Card 90 := ⟨(regular axesP090 totalDomain),3,[2],pageP090⟩

theorem pageP091 : Page (select 91) (regular axesP091 totalDomain) 3 [2] := by
  apply bound scopeP091 domainP091 (by decide) (by simp)
  exact on_grid scopeP091 domainP091
def cardP091 : Card 91 := ⟨(regular axesP091 totalDomain),3,[2],pageP091⟩

theorem pageP092 : Page (select 92) (broad axesP092 1 (fun x => between 1 x 3) totalDomain) 3 [1] := by
  apply bound scopeP092 domainP092 (by decide) (by simp)
  rw [routeP092]
  exact fromP092
def cardP092 : Card 92 := ⟨(broad axesP092 1 (fun x => between 1 x 3) totalDomain),3,[1],pageP092⟩

theorem pageP093 : Page (select 93) (regular axesP093 totalDomain) 3 [1] := by
  apply bound scopeP093 domainP093 (by decide) (by simp)
  exact on_grid scopeP093 domainP093
def cardP093 : Card 93 := ⟨(regular axesP093 totalDomain),3,[1],pageP093⟩

theorem pageP094 : Page (select 94) (regular axesP094 totalDomain) 4 [2] := by
  apply bound scopeP094 domainP094 (by decide) (by simp)
  exact on_grid scopeP094 domainP094
def cardP094 : Card 94 := ⟨(regular axesP094 totalDomain),4,[2],pageP094⟩

theorem pageP095 : Page (select 95) (regular axesP095 totalDomain) 3 [1] := by
  apply bound scopeP095 domainP095 (by decide) (by simp)
  exact on_grid scopeP095 domainP095
def cardP095 : Card 95 := ⟨(regular axesP095 totalDomain),3,[1],pageP095⟩

theorem pageP096 : Page (select 96) (regular axesP096 totalDomain) 3 [1] := by
  apply bound scopeP096 domainP096 (by decide) (by simp)
  exact on_grid scopeP096 domainP096
def cardP096 : Card 96 := ⟨(regular axesP096 totalDomain),3,[1],pageP096⟩

theorem pageP097 : Page (select 97) (regular axesP097 totalDomain) 3 [1] := by
  apply bound scopeP097 domainP097 (by decide) (by simp)
  exact on_grid scopeP097 domainP097
def cardP097 : Card 97 := ⟨(regular axesP097 totalDomain),3,[1],pageP097⟩

end Ledger.Layout
