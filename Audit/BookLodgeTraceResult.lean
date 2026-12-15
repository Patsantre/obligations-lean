import Audit.BookLodgeTraceRequests
namespace Obligations.Audit.BookLodgeTrace
open Deposit BookLodging
variable {v : Venue} {day : Nat}

def finishDay : Nat → Rows → Nat
  | last, [] => last
  | _, (t,_)::xs => finishDay t xs

theorem finish (d q : Cash v day) (xs : Rows) (h : replay d xs = .ok q) :
    q.lastDay = finishDay d.lastDay xs := by
  induction xs generalizing d with
  | nil => cases h; rfl
  | cons row xs ih =>
    cases a : d.step row.1 row.2 with
    | error err => simp [replay,a,Except.bind] at h
    | ok r =>
      have e := ih r (by simpa [replay,a,Except.bind] using h)
      rw [(clock d r _ _ a).1] at e
      exact e

def obstacle (o : Obstacles) :=
  o.cannotPerformBecauseOfFactsBelow = true ∧
  (o.creditorAndAuthorizedRecipientAbsentAtPlace = true ∨
    (o.creditorIncapable = true ∧ o.withoutRepresentative = true) ∨
    o.obviouslyUncertainCreditor = true ∨ o.evasionOrOtherCreditorDelay = true)

theorem cause (o : Obstacles) : o.ground ≠ .none ↔ obstacle o := by
  rcases o with ⟨a,b,c,d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [Obstacles.ground,obstacle]

def basisOK (v : Venue) : Basis → Prop
  | .legal o => v ≠ .court false ∧ obstacle o
  | .contractualClause => v = .notary
  | .jointEscrowApplication => False

theorem route_iff (a : Asset) (v : Venue) (b : Basis) :
    route .book2016 a v b = .ordinaryDeposit ↔
      (a = .money ∨ a = .security) ∧ basisOK v b := by
  cases a <;> cases b <;> simp [route,basisOK,cause,and_assoc,and_comm,and_left_comm]

structure File where
  venue : Venue
  basis : Basis
  lodged : Nat
  principal : Nat
  events : Rows
  asOf : Nat
  yield : Nat

def calculate (f : File) : Option (Cash f.venue f.lodged) := do
  let d ← lodge .book2016 .money f.venue f.basis f.lodged f.principal
  (replay d f.events).toOption

def good (f : File) (s : Stage) :=
  basisOK f.venue f.basis ∧ trace f.lodged .held f.events = some s ∧
  finishDay f.lodged f.events ≤ f.asOf

theorem valid_iff (f : File) (s : Stage) :
    (∃ q, calculate f = some q ∧ state q = s ∧ q.lastDay ≤ f.asOf) ↔ good f s := by
  have b := route_iff .money f.venue f.basis
  simp only [true_or,true_and] at b
  unfold calculate good
  cases a : lodge .book2016 .money f.venue f.basis f.lodged f.principal with
  | none =>
    have u : ¬ basisOK f.venue f.basis := by
      intro h
      simp [lodge,b.mpr h] at a
    simp [u]
  | some d =>
    have init : basisOK f.venue f.basis ∧ d.edition = .book2016 ∧
        d.lastDay = f.lodged ∧ state d = .held := by
      unfold lodge at a
      split at a
      · rename_i h
        cases a
        exact ⟨b.mp h,rfl,rfl,rfl⟩
      contradiction
    obtain ⟨ok,e,l,p⟩ := init
    have eq := projects d e f.events
    rw [l,p] at eq
    cases z : replay d f.events with
    | error err => simp [z,← eq,ok,Except.toOption]
    | ok q => simp [z,← eq,ok,Except.toOption,finish d q _ z,l]

end Obligations.Audit.BookLodgeTrace
