import Audit.BookClaimHistoryRun
namespace Obligations.Audit.BookClaimHistoryRows
open BookClaimSetoff (Timing basisDay)
open BookClaimSetoffCase (data link u balances)
open BookClaimMixedTests (r)
open BookClaimRationalOrder (Trial)
open BookClaimCessionTests (buyer)
open BookOverdue (day)
open BookPointLinks (Receipt)
open BookClaimOpening (Key source)
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open BookClaimBook BookClaimHistory
open Discharge
open Subsidiary (Portion)

open BookClaimHistoryRun
variable (k z : Nat) (s : Timing) (law pact : Option Bool)

def a (z : Nat) := item main "1:a" 11 ⟨0,z⟩
def b (k z : Nat) := item main "1:b" 11 ⟨30*k,59*k-z⟩
def c (k z : Nat) := item main "2:b" 12 ⟨59*k-z,290*k⟩
def f (k : Nat) := item price "1:c" 11 ⟨0,10*k⟩
def g (k : Nat) := item price "2:c" 12 ⟨10*k,100*k⟩
def front := (if 0 < z then [a z] else []) ++ (if z < 29*k then [b k z] else [])
def first := front k z ++ [c k z]
def second := [f k,g k]
abbrev ledger := (file k z s law pact).book

theorem picks (pos : 0 < k) (le : z ≤ 29*k) :
    pick (ledger k z s law pact) main 20 = first k z ∧
    pick (ledger k z s law pact) price 20 = second k ∧
    pick (ledger k z s law pact) main 11 = front k z ∧
    pick (ledger k z s law pact) price 11 = [f k] ∧
    pick (ledger k z s law pact) reverseKey 20 = [] := by
  have p : 30*k < 59*k-z ↔ z < 29*k := by omega
  have q : 59*k-z < 290*k := by omega
  have i : 0 < 10*k := by omega
  have j : 10*k < 100*k := by omega
  simp only [pick,ledger,file,rows,part,p,q,i,j,if_true,first,front]
  split <;> split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem range (key : Key) (n t l h : Nat) (ok : l ≤ h) (hi : h ≤ n) :
    (duty key n t).range (.part ⟨l,h⟩) = .ok ⟨l,h⟩ := by
  simp [Duty.range,duty,Delay.Case.whole,Nat.not_lt.mpr ok,Nat.not_lt.mpr hi]

def sale := duty price (100*k) 7
def base := duty main (290*k) 10

def entered (d : D) (rs : List Row) : Hist :=
  {d.case with ends := rs.reverse.map (fun x =>
    event d.case x (match x.extent with | .part p => p | .whole => d.case.whole))}

macro "postRows" : tactic => `(tactic|
  repeat' first
  | exact Path.nil _
  | apply Path.cons
    · simp (config := {decide := true}) [fresh,item]
    · rfl
    · apply range <;> omega
    · rfl
    · rfl)

theorem salePath (pos : 0 < k) :
    Path (sale k) price (second k) (sale k).case (second k).eraseDups
      (entered (sale k) (second k)) := by
  change Path _ _ _ _ [f k,g k] _
  unfold second f g sale
  postRows

theorem paths (pos : 0 < k) (le : z ≤ 29*k) :
    Path (base k) main (first k z) (base k).case (first k z).eraseDups
      (entered (base k) (first k z)) ∧
    Path (base k) main (front k z) (base k).case (front k z).eraseDups
      (entered (base k) (front k z)) := by
  simp only [first,front]
  split <;> split
  all_goals first | omega | skip
  all_goals simp only [List.cons_append,List.nil_append]
  all_goals constructor
  all_goals unfold base
  all_goals simp only [a,b,c]
  all_goals postRows

end Obligations.Audit.BookClaimHistoryRows
