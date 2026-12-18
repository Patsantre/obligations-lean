import Extended
import ScopeShares

namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem pageP049 : Page (select 49) (broad axesP049 6 (fun _ => true) totalDomain) 6 [2] := by
  apply bound scopeP049 domainP049 (by decide) (by simp)
  rw [routeP049]
  exact fromP049
def cardP049 : Card 49 := ⟨(broad axesP049 6 (fun _ => true) totalDomain),6,[2],pageP049⟩

theorem pageP050 : Page (select 50) (regular axesP050 totalDomain) 5 [3] := by
  apply bound scopeP050 domainP050 (by decide) (by simp)
  exact on_grid scopeP050 domainP050
def cardP050 : Card 50 := ⟨(regular axesP050 totalDomain),5,[3],pageP050⟩

theorem pageP051 : Page (select 51) (regular axesP051 totalDomain) 5 [2] := by
  apply bound scopeP051 domainP051 (by decide) (by simp)
  exact on_grid scopeP051 domainP051
def cardP051 : Card 51 := ⟨(regular axesP051 totalDomain),5,[2],pageP051⟩

theorem pageP052 : Page (select 52) (regular axesP052 totalDomain) 5 [4] := by
  apply bound scopeP052 domainP052 (by decide) (by simp)
  exact on_grid scopeP052 domainP052
def cardP052 : Card 52 := ⟨(regular axesP052 totalDomain),5,[4],pageP052⟩

theorem pageP053 : Page (select 53) (regular axesP053 totalDomain) 3 [0] := by
  apply bound scopeP053 domainP053 (by decide) (by simp)
  exact on_grid scopeP053 domainP053
def cardP053 : Card 53 := ⟨(regular axesP053 totalDomain),3,[0],pageP053⟩

theorem pageP054 : Page (select 54) (regular axesP054 totalDomain) 3 [0] := by
  apply bound scopeP054 domainP054 (by decide) (by simp)
  exact on_grid scopeP054 domainP054
def cardP054 : Card 54 := ⟨(regular axesP054 totalDomain),3,[0],pageP054⟩

theorem pageP055 : Page (select 55) (regular axesP055 totalDomain) 4 [0] := by
  apply bound scopeP055 domainP055 (by decide) (by simp)
  exact on_grid scopeP055 domainP055
def cardP055 : Card 55 := ⟨(regular axesP055 totalDomain),4,[0],pageP055⟩

theorem pageP056 : Page (select 56) (regular axesP056 totalDomain) 4 [0,1] := by
  apply bound scopeP056 domainP056 (by decide) (by simp)
  exact on_grid scopeP056 domainP056
def cardP056 : Card 56 := ⟨(regular axesP056 totalDomain),4,[0,1],pageP056⟩

theorem eitherP056 (v : Facts) (s t : Sheet) (a b : Nat)
    (ha : answer (select 56 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 0 ≠ some a ∨ r.get? 1 ≠ some b) :
    accepts (select 56 v) t = false := rejects pageP056 v s t a b ha bad

theorem pageP057 : Page (select 57) (regular axesP057 totalDomain) 5 [0] := by
  apply bound scopeP057 domainP057 (by decide) (by simp)
  exact on_grid scopeP057 domainP057
def cardP057 : Card 57 := ⟨(regular axesP057 totalDomain),5,[0],pageP057⟩

theorem pageP058 : Page (select 58) (regular axesP058 totalDomain) 3 [2] := by
  apply bound scopeP058 domainP058 (by decide) (by simp)
  exact on_grid scopeP058 domainP058
def cardP058 : Card 58 := ⟨(regular axesP058 totalDomain),3,[2],pageP058⟩

theorem pageP059 : Page (select 59) (regular axesP059 totalDomain) 3 [0] := by
  apply bound scopeP059 domainP059 (by decide) (by simp)
  exact on_grid scopeP059 domainP059
def cardP059 : Card 59 := ⟨(regular axesP059 totalDomain),3,[0],pageP059⟩

theorem pageP060 : Page (select 60) (regular axesP060 totalDomain) 4 [2] := by
  apply bound scopeP060 domainP060 (by decide) (by simp)
  exact on_grid scopeP060 domainP060
def cardP060 : Card 60 := ⟨(regular axesP060 totalDomain),4,[2],pageP060⟩

theorem pageP061 : Page (select 61) (regular axesP061 totalDomain) 4 [0] := by
  apply bound scopeP061 domainP061 (by decide) (by simp)
  exact on_grid scopeP061 domainP061
def cardP061 : Card 61 := ⟨(regular axesP061 totalDomain),4,[0],pageP061⟩

theorem pageP062 : Page (select 62) (regular axesP062 totalDomain) 3 [1] := by
  apply bound scopeP062 domainP062 (by decide) (by simp)
  exact on_grid scopeP062 domainP062
def cardP062 : Card 62 := ⟨(regular axesP062 totalDomain),3,[1],pageP062⟩

theorem pageP063 : Page (select 63) (regular axesP063 totalDomain) 5 [4] := by
  apply bound scopeP063 domainP063 (by decide) (by simp)
  exact on_grid scopeP063 domainP063
def cardP063 : Card 63 := ⟨(regular axesP063 totalDomain),5,[4],pageP063⟩

theorem pageP064 : Page (select 64) (regular axesP064 totalDomain) 3 [1] := by
  apply bound scopeP064 domainP064 (by decide) (by simp)
  exact on_grid scopeP064 domainP064
def cardP064 : Card 64 := ⟨(regular axesP064 totalDomain),3,[1],pageP064⟩

theorem pageP065 : Page (select 65) (regular axesP065 totalDomain) 5 [3] := by
  apply bound scopeP065 domainP065 (by decide) (by simp)
  exact on_grid scopeP065 domainP065
def cardP065 : Card 65 := ⟨(regular axesP065 totalDomain),5,[3],pageP065⟩

theorem pageP066 : Page (select 66) (regular axesP066 totalDomain) 4 [0] := by
  apply bound scopeP066 domainP066 (by decide) (by simp)
  exact on_grid scopeP066 domainP066
def cardP066 : Card 66 := ⟨(regular axesP066 totalDomain),4,[0],pageP066⟩

end Ledger.Layout
