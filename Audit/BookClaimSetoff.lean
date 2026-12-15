import Audit.BookClaimRationalFraction
import Audit.BookSetoffNoticeTests
import Audit.BookAssignedTests
import Audit.BookStrictTests
namespace Obligations.Audit.BookClaimSetoff
open BookOverdue (day)
open AssignedSetoff (Reading)
open BookStrict (file recorded)
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

inductive Timing where
  | basis | maturity
  deriving DecidableEq

def basisDay : Timing → Nat
  | .basis => 12
  | .maturity => 10

def data (s : Timing) (law pact : Option Bool) : BookStrict.Input Nat :=
  let x := file 1 1 1 (day (basisDay s))
  let m := BookProhibit.notice 12 law pact
  let t := match s with
    | .basis => x.notice.active.term
    | .maturity => m.active.term
  {x with notice := {x.notice with active := {x.notice.active with term := t}, prohibitions := m.prohibitions}}

def posted (s : Timing) (law pact : Option Bool) (r : Reading) :=
  BookStrict.amount (recorded (data s law pact) r (some (day 12)))

def timing (s : Timing) (r : Reading) :=
  BookAssigned.amount r (basisDay s) 12 12 (s == .basis)

def limit (s : Timing) (law pact : Option Bool) (r : Reading) : Option Nat :=
  match timing s r with
  | .ok 0 => some 0
  | .ok 1 => (BookProhibit.clear law pact).map fun b => if b then 1 else 0
  | _ => none

theorem coincidence (b : Nat) (le : b ≤ 20) :
    BookAssigned.amount .inclusive322 b b b true = .ok 1 ∧
    BookAssigned.amount .sarbash2016 b b b true = .ok 0 := by
  have a := BookAssigned.boundaryCase b le
  refine ⟨a.1,?_⟩
  change AssignedSetoff.eligible .sarbash2016 (file 1 1 1 (day b)).notice
    (file 1 1 1 (day b)).counter (file 1 1 1 (day b)).basis (file 1 1 1 (day b)).cut (some (day b)) = _
  rw [BookSetoffNotice.amount (file 1 1 1 (day b))]
  simp [file,day,Surety.Moment.before,Option.any]

theorem readings (s : Timing) (r : Reading) :
    timing s r = .ok (match s,r with
      | .basis,.inclusive322 | _,.plenum54 => 1
      | _,_ => 0) := by
  cases s <;> cases r <;> first | exact (coincidence 12 (by decide)).1 |
    exact (coincidence 12 (by decide)).2 | rfl

theorem decision (s : Timing) (law pact : Option Bool) (r : Reading) :
    limit s law pact r =
      if r = .sarbash2016 ∨ (r = .inclusive322 ∧ s = .maturity) ∨
        law = some true ∨ pact = some true then some 0
      else if law = none ∨ pact = none then none else some 1 := by
  rw [limit,readings,BookProhibit.veto]
  cases s <;> cases r <;> simp <;> split <;> simp_all <;> split <;> simp_all

theorem verify (s : Timing) (law pact : Option Bool) (r : Reading) :
    (posted s law pact r).toOption = limit s law pact r := by
  match law,pact with
  | none,none => cases s <;> cases r <;> rfl
  | some a,none => cases a <;> cases s <;> cases r <;> rfl
  | none,some b => cases b <;> cases s <;> cases r <;> rfl
  | some a,some b => cases a <;> cases b <;> cases s <;> cases r <;> rfl

end Obligations.Audit.BookClaimSetoff
