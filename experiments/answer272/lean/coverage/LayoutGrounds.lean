import Extended
import ScopeGrounds

namespace Ledger.Layout
open Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem pageP001 : Page (select 1) (broad axesP001 6 (fun x => between 1 x 20) totalDomain) 2 [0] := by
  apply bound scopeP001 domainP001 (by decide) (by simp)
  rw [routeP001]
  exact fromP001
def cardP001 : Card 1 := ⟨(broad axesP001 6 (fun x => between 1 x 20) totalDomain),2,[0],pageP001⟩

theorem pageP002 : Page (select 2) (regular axesP002 totalDomain) 3 [0,1] := by
  apply bound scopeP002 domainP002 (by decide) (by simp)
  exact on_grid scopeP002 domainP002
def cardP002 : Card 2 := ⟨(regular axesP002 totalDomain),3,[0,1],pageP002⟩

theorem eitherP002 (v : Facts) (s t : Sheet) (a b : Nat)
    (ha : answer (select 2 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 0 ≠ some a ∨ r.get? 1 ≠ some b) :
    accepts (select 2 v) t = false := rejects pageP002 v s t a b ha bad

theorem pageP003 : Page (select 3) (regular axesP003 totalDomain) 3 [0] := by
  apply bound scopeP003 domainP003 (by decide) (by simp)
  exact on_grid scopeP003 domainP003
def cardP003 : Card 3 := ⟨(regular axesP003 totalDomain),3,[0],pageP003⟩

theorem pageP004 : Page (select 4) (regular axesP004 totalDomain) 3 [1] := by
  apply bound scopeP004 domainP004 (by decide) (by simp)
  exact on_grid scopeP004 domainP004
def cardP004 : Card 4 := ⟨(regular axesP004 totalDomain),3,[1],pageP004⟩

theorem pageP005 : Page (select 5) (regular axesP005 totalDomain) 4 [0] := by
  apply bound scopeP005 domainP005 (by decide) (by simp)
  exact on_grid scopeP005 domainP005
def cardP005 : Card 5 := ⟨(regular axesP005 totalDomain),4,[0],pageP005⟩

theorem pageP006 : Page (select 6) (regular axesP006 totalDomain) 3 [2] := by
  apply bound scopeP006 domainP006 (by decide) (by simp)
  exact on_grid scopeP006 domainP006
def cardP006 : Card 6 := ⟨(regular axesP006 totalDomain),3,[2],pageP006⟩

theorem pageP007 : Page (select 7) (regular axesP007 totalDomain) 4 [2] := by
  apply bound scopeP007 domainP007 (by decide) (by simp)
  exact on_grid scopeP007 domainP007
def cardP007 : Card 7 := ⟨(regular axesP007 totalDomain),4,[2],pageP007⟩

theorem pageP008 : Page (select 8) (regular axesP008 totalDomain) 4 [1,2] := by
  apply bound scopeP008 domainP008 (by decide) (by simp)
  exact on_grid scopeP008 domainP008
def cardP008 : Card 8 := ⟨(regular axesP008 totalDomain),4,[1,2],pageP008⟩

theorem eitherP008 (v : Facts) (s t : Sheet) (a b : Nat)
    (ha : answer (select 8 v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? 1 ≠ some a ∨ r.get? 2 ≠ some b) :
    accepts (select 8 v) t = false := rejects pageP008 v s t a b ha bad

theorem pageP009 : Page (select 9) (regular axesP009 totalDomain) 3 [2] := by
  apply bound scopeP009 domainP009 (by decide) (by simp)
  exact on_grid scopeP009 domainP009
def cardP009 : Card 9 := ⟨(regular axesP009 totalDomain),3,[2],pageP009⟩

theorem pageP010 : Page (select 10) (regular axesP010 totalDomain) 3 [2] := by
  apply bound scopeP010 domainP010 (by decide) (by simp)
  exact on_grid scopeP010 domainP010
def cardP010 : Card 10 := ⟨(regular axesP010 totalDomain),3,[2],pageP010⟩

theorem pageP011 : Page (select 11) (regular axesP011 totalDomain) 3 [1] := by
  apply bound scopeP011 domainP011 (by decide) (by simp)
  exact on_grid scopeP011 domainP011
def cardP011 : Card 11 := ⟨(regular axesP011 totalDomain),3,[1],pageP011⟩

theorem pageP012 : Page (select 12) (regular axesP012 totalDomain) 4 [0] := by
  apply bound scopeP012 domainP012 (by decide) (by simp)
  exact on_grid scopeP012 domainP012
def cardP012 : Card 12 := ⟨(regular axesP012 totalDomain),4,[0],pageP012⟩

theorem pageP013 : Page (select 13) (regular axesP013 totalDomain) 3 [0] := by
  apply bound scopeP013 domainP013 (by decide) (by simp)
  exact on_grid scopeP013 domainP013
def cardP013 : Card 13 := ⟨(regular axesP013 totalDomain),3,[0],pageP013⟩

theorem pageP014 : Page (select 14) (regular axesP014 totalDomain) 5 [4] := by
  apply bound scopeP014 domainP014 (by decide) (by simp)
  exact on_grid scopeP014 domainP014
def cardP014 : Card 14 := ⟨(regular axesP014 totalDomain),5,[4],pageP014⟩

end Ledger.Layout
