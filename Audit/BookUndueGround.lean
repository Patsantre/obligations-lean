import Audit.BookPostingsIntegration
import Audit.FormationCheck
namespace Obligations.Audit.BookUndue
open Formation BookCoincide
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Transfer where
  ref : String
  id : String
  payer : String
  recipient : String
  time : Moment
  due : Nat
  sent : Nat

structure Proof where
  portion : Nat
  received : Evidence
  mistaken : Evidence
  ungrounded : Evidence

variable (t : Transfer) (p : Proof) (cut seen : Moment)

def surplus := t.sent - t.due

def origin : Origin String :=
  ⟨⟨t.ref,t.id,t.recipient,t.payer⟩,p.portion,.enrichment,t.time,t.time,p.received,p.ungrounded⟩

def admitted :=
  t.recipient ≠ t.payer ∧ 0 < p.portion ∧ p.portion ≤ surplus t ∧
  cut.before t.time = false ∧ seen.before cut = false ∧
  p.received.atTime seen = some true ∧ p.mistaken.atTime seen = some true ∧
  p.ungrounded.atTime seen = some true

inductive Status where
  | inconsistent | unknown | rejected | established
  deriving DecidableEq, Repr

def review : Status :=
  if t.recipient = t.payer ∨ p.portion = 0 ∨ p.portion > surplus t ∨ seen.before cut then .inconsistent
  else match Delay.together [Formation.assess (origin t p) cut seen,p.mistaken.atTime seen] with
       | none => .unknown
       | some true => .established
       | some false => .rejected

theorem basis : Formation.assess (origin t p) cut seen = some true ↔
    cut.before t.time = false ∧ seen.before cut = false ∧
    p.received.atTime seen = some true ∧ p.ungrounded.atTime seen = some true := by
  rw [Formation.exact]
  simp [Formation.established,origin,Ground.creates,Surety.Moment.before]

theorem review_exact : review t p cut seen = .established ↔ admitted t p cut seen := by
  have pair (x y : Option Bool) :
      (match Delay.together [x,y] with
       | none => Status.unknown
       | some true => .established
       | some false => .rejected) = .established ↔ x = some true ∧ y = some true := by
    cases x with
    | none => cases y <;> simp [Delay.together] <;> split <;> simp_all
    | some a => cases a <;> cases y with
      | none => decide
      | some b => cases b <;> decide
  unfold review admitted
  split
  · rename_i h
    constructor
    · intro bad; contradiction
    rintro ⟨ne,lt,le,_,date,_⟩
    simp [ne,Nat.ne_of_gt lt,Nat.not_lt.mpr le,date] at h
  rename_i ok
  simp only [pair,basis]
  simp at ok
  exact ⟨fun ⟨⟨a,b,c,d⟩,e⟩ => ⟨ok.1,Nat.pos_of_ne_zero ok.2.1,ok.2.2.1,a,b,c,e,d⟩,
    fun ⟨_,_,_,a,b,c,e,d⟩ => ⟨⟨a,b,c,d⟩,e⟩⟩

end Obligations.Audit.BookUndue
