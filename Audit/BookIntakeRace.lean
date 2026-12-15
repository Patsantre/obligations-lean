import Audit.BookIntakeWork
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


open BookExit hiding t
variable (f : Finale Party) (r : Profile)
local notation "A" => f.account
local notation "V" => f.provider
local notation "E" => f.vote
local notation "T" => BookExit.t f.account
set_option maxHeartbeats 600000

def clearResult {Err X : Type} (x : Except Err (Option X)) :=
  accepts x Option.isNone

theorem clear_exact {Err X : Type} (x : Except Err (Option X)) :
    clearResult x = true ↔ x = .ok none := by
  cases x with
  | error _ => simp [clearResult,accepts]
  | ok o => cases o <;> simp [clearResult,accepts]

open Damages.IndividualDelivery

@[noinline, nospecialize] def checkObstacle {K X : Type} [DecidableEq K] [DecidableEq X] (c : Claim K Party X)
    (give : Right → K → Option X) (cut seen : Moment) :=
  clearResult (c.obstacle give cut seen)

@[noinline, nospecialize] def pairTest {X : Type} [DecidableEq X] (p : PriorityPair String Party X) (cut seen : Moment) :=
  checkObstacle p.first p.give cut seen &&
  checkObstacle p.second p.give cut seen

def raceTest :=
  decide (f.account.key.creditor ≠ f.rival) && pairTest (race A f.rival) (T 8) (T 9)

theorem race_exact : raceTest f = true ↔ (race A f.rival).supported (T 8) (T 9) := by
  simp only [raceTest,pairTest,checkObstacle,Bool.and_eq_true,decide_eq_true_iff,clear_exact,and_assoc]
  constructor
  · rintro ⟨diff,x,y⟩
    refine ⟨.inl rfl,rfl,rfl,rfl,rfl,rfl,rfl,diff,x,y,⟨T 2,T 4,?_,?_,?_⟩,?_,?_⟩
    · change T 2 = T 2 ∧ T 2 = T 2 ∧ (T 2).before (T 2) = false ∧
        (T 6).before (T 2) = false ∧ (T 9).before (T 2) = false
      simp [Surety.Moment.before,BookExit.t] <;> omega
    · change T 4 = T 4 ∧ T 4 = T 4 ∧ (T 4).before (T 4) = false ∧
        (T 6).before (T 4) = false ∧ (T 9).before (T 4) = false
      simp [Surety.Moment.before,BookExit.t] <;> omega
    · change (T 2).before (T 4) = true
      simp [Surety.Moment.before,BookExit.t] <;> omega
    all_goals change (T 9).before (T 8) = false; simp [Surety.Moment.before,BookExit.t] <;> omega
  rintro ⟨_,_,_,_,_,_,_,diff,x,y,_⟩
  exact ⟨diff,x,y⟩

end Obligations.Audit.BookFill.Intake
