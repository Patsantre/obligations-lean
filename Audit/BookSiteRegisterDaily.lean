import Audit.BookSiteRegisterInitial
namespace Obligations.Audit.BookSiteRegister
open PlaceOfPerformance BookSite
open PerformanceCosts (Role)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def ordered (p start : Nat) : List (Move Nat) → Bool
  | [] => true
  | m::ms => decide (m.old = p ∧ start ≤ m.change.effectiveDay) &&
      ordered m.change.destination (m.change.effectiveDay+1) ms

theorem orderedExact (p start : Nat) (ms : List (Move Nat)) :
    ordered p start ms = true ↔ chain p start ms := by
  induction ms generalizing p start with
  | nil => simp [ordered,chain]
  | cons m ms ih => simp [ordered,chain,ih,and_assoc]

def fits (v : Version) := consistent v && ordered (origin v) 0 v.moves

def event (d : Nat) : List (Move Nat) → Option (Move Nat)
  | [] => none
  | m::ms => if m.change.effectiveDay = d then some m else event d ms

def bill (who : Role) (d : Nat) : List (Move Nat) → Nat
  | [] => 0
  | m::ms => (if m.change.effectiveDay ≤ d ∧ m.change.additionalCostBearer duty = who
      then m.extra else 0) + bill who d ms

theorem bearers (m : Move Nat) :
    m.change.additionalCostBearer duty = m.change.causedBy ∧
    m.change.additionalRiskBearer duty = m.change.causedBy := by
  obtain ⟨e,c,b⟩ := allocation duty m
  rw [e,and_self]
  cases h : m.change.causedBy
  · exact b h
  · exact c h

theorem billExact (who : Role) (d : Nat) (ms : List (Move Nat)) :
    bill who d ms = charge who d ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [bill,charge,ih,(bearers m).1]

structure Daily where
  place : Nat
  debtor : Nat
  creditor : Nat
  risk : Option Role
  deriving DecidableEq

def daily (p : Nat) (ms : List (Move Nat)) (d : Nat) : Daily :=
  ⟨location p d ms,charge .debtor d ms,charge .creditor d ms,
    (event d ms).map (fun m => m.change.causedBy)⟩

def accounts (p : Nat) (ms : List (Move Nat)) (d : Nat) (a : Daily) :=
  a.place = location p d ms ∧ a.debtor = bill .debtor d ms ∧
  a.creditor = bill .creditor d ms ∧ a.debtor + a.creditor = total d ms ∧
  a.risk = (event d ms).map (fun m => m.change.additionalRiskBearer duty)

theorem accountsExact (p : Nat) (ms : List (Move Nat)) (d : Nat) (a : Daily) :
    accounts p ms d a ↔ a = daily p ms d := by
  have e : (fun m : Move Nat => m.change.additionalRiskBearer duty) =
      (fun m : Move Nat => m.change.causedBy) := funext fun m => (bearers m).2
  rcases a with ⟨q,x,y,r⟩
  simp only [accounts,billExact,e,daily,Daily.mk.injEq]
  constructor
  · exact fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩
  rintro ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨rfl,rfl,rfl,costs d ms,rfl⟩

abbrev Record := Nat × (Nat → Daily)
def record (v : Version) : Record := (origin v,daily (origin v) v.moves)
def records (v : Version) (r : Record) :=
  resolves duty (address v) v.kind v.special r.1 ∧ chain r.1 0 v.moves ∧
    ∀ d, accounts r.1 v.moves d (r.2 d)

theorem recordsExact (v : Version) (r : Record) :
    records v r ↔ fits v = true ∧ r = record v := by
  rcases r with ⟨p,f⟩
  simp only [records,originExact,accountsExact,record,fits,Bool.and_eq_true,orderedExact,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a,rfl⟩,b,c⟩
    exact ⟨⟨a,b⟩,rfl,funext c⟩
  rintro ⟨⟨a,b⟩,rfl,rfl⟩
  exact ⟨⟨a,rfl⟩,b,fun _ => rfl⟩

end Obligations.Audit.BookSiteRegister
