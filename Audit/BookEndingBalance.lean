import Audit.BookEnding
import Audit.OpenPartsConsistency
import Audit.PersonalLiquidationConsistency

namespace Obligations.Audit.BookEnding
open Discharge
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)
variable {P : Type} [DecidableEq P]

-- Обобщение расчёта из SoleHeirIdentity.whole_record_zero на любую полную запись.
theorem covered (b : Book String P) (row : Record String P) (cut known : Moment)
    (mem : row ∈ b.records) (whole : row.extent = .whole)
    (reached : cut.before row.when = false)
    (confirmedRow : Delay.together [row.ground.applies row.target known,row.happened.atTime known] = some true)
    (amount : Nat) (balance : b.remaining row.target cut known = .ok amount) : amount = 0 := by
  cases found : b.findDuty row.target with
  | error err => simp [Discharge.Book.remaining,found,bind,Except.bind] at balance
  | ok d =>
    cases hist : b.history row.target cut known with
    | error err => simp [Discharge.Book.remaining,found,hist,bind,Except.bind] at balance
    | ok c =>
      obtain ⟨part,range,applied⟩ := b.history_records_confirmed _ d _ _ c found hist
        row mem rfl reached
      have yes := applied confirmedRow
      obtain ⟨x,hx,ref,_,date,sectionEq,_,confirmed⟩ := yes
      rw [whole] at range
      cases pos : c.position part cut known with
      | error err => simp [Discharge.Book.remaining,found,hist,range,pos,bind,Except.bind] at balance
      | ok v =>
        have same := congrArg (fun (h : Delay.Case String P) => h.schedule.ref)
          (b.history_preserves_facts _ d _ _ c found hist).2
        have zero := OpenPartsConsistency.confirmed_cover_zero c part cut known .atEvent false v pos (by
          intro u lo hi
          refine ⟨x,hx,⟨ref.trans same.symm,?_,confirmed⟩,?_⟩
          · simp [date,Delay.Side.reached,reached]
          · simp [sectionEq,Subsidiary.Portion.has,lo,hi])
        simpa [Discharge.Book.remaining,found,hist,range,pos,bind,Except.bind,pure,Except.pure,zero] using balance.symm

variable (e : Death.Event P) (bond : Death.Bond P) (r : Liquidation.Registry P)
  (noOther : Evidence) (cut seen : Moment) (b out : Book String P)

theorem inactiveDeath (ok : e.personalBook bond b cut seen = .ok out)
    (off : e.status bond cut seen ≠ .ok .personallyEnded) : out = b.throughDate cut := by
  cases h : e.status bond cut seen with
  | error err => simp [Death.Event.personalBook,h,bind,Except.bind] at ok
  | ok status =>
    cases status <;> simp [Death.Event.personalBook,h,bind,Except.bind,pure,Except.pure,
      throw,MonadExcept.throw] at ok off
    exact ok.symm

theorem inactiveEnd (ok : r.ordinaryDebt bond.key b noOther cut seen = .ok out)
    (off : r.ended cut seen ≠ .ok true) : out = b.throughDate cut := by
  unfold Liquidation.Registry.ordinaryDebt at ok
  split at ok
  · cases ok
  cases h : r.ended cut seen with
  | error err => simp [h,bind,Except.bind,pure,Except.pure] at ok
  | ok flag =>
    cases flag <;> simp [h,bind,Except.bind,pure,Except.pure] at ok off
    exact ok.symm

private theorem evidence {E : Type} (x : Option Bool) (err : E) (y : Bool)
    (h : x.elim (.error err : Except E Bool) pure = .ok y) (yes : y = true) :
    x = some true := by
  cases x <;> cases h
  rw [yes]

theorem deathFacts (onDate : e.status bond cut seen = .ok .personallyEnded) :
    cut.before e.when = false ∧ e.deathProved.atTime seen = some true ∧
    (proofAt bond).atTime seen = some true := by
  simp [Death.Event.status,bind,Except.bind,pure,Except.pure,throw,MonadExcept.throw] at onDate
  repeat' first | split at onDate | contradiction
  all_goals cases onDate
  all_goals
    rename_i v1 known1 nonzero _ v2 known2 yes
    refine ⟨?_,evidence _ (.factNeeded e.id : Damages.Issue String) v1 known1 (by simpa using nonzero),
      evidence _ (.factNeeded e.id : Damages.Issue String) v2 known2 yes⟩
    cases clock : cut.before e.when
    · rfl
    · simp [clock] at *

theorem endFacts (onDate : r.ended cut seen = .ok true) :
    cut.before r.when = false ∧ r.established.atTime seen = some true := by
  simp [Liquidation.Registry.ended,bind,Except.bind,pure,Except.pure,throw,MonadExcept.throw] at onDate
  repeat' first | split at onDate | contradiction
  all_goals cases onDate
  all_goals
    constructor
    · cases clock : cut.before r.when
      · rfl
      · simp [clock] at *
    · apply evidence _ (.evidence r.id : Liquidation.Issue) _ <;> first | assumption | simp_all

theorem noSuccessor (onDate : r.ended cut seen = .ok true)
    (ok : r.ordinaryDebt bond.key b noOther cut seen = .ok out) :
    noOther.atTime seen = some true := by
  simp [Liquidation.Registry.ordinaryDebt,onDate,bind,Except.bind,pure,Except.pure,
    throw,MonadExcept.throw] at ok
  split at ok <;> try contradiction
  split at ok
  · cases ok
  split at ok
  · cases ok
  rename_i v h yes
  exact evidence _ (.evidence r.id : Liquidation.Issue) v h (by simpa using yes)

theorem same_balance (first second other : Book String P)
    (d : e.personalBook bond b cut seen = .ok first)
    (dl : r.ordinaryDebt bond.key first noOther cut seen = .ok out)
    (l : r.ordinaryDebt bond.key b noOther cut seen = .ok second)
    (ld : e.personalBook bond second cut seen = .ok other)
    (m n : Nat) (left : out.remaining bond.key cut seen = .ok m)
    (right : other.remaining bond.key cut seen = .ok n) :
    m = n ∧ ((e.status bond cut seen = .ok .personallyEnded ∨ r.ended cut seen = .ok true) → m = 0) := by
  have same := order_independent _ _ _ _ _ _ _ _ _ _ _ _ d dl l ld
  by_cases death : e.status bond cut seen = .ok .personallyEnded
  · obtain ⟨clock,proved,personalProof⟩ := deathFacts _ _ _ _ death
    have mem : deathRow e bond ∈ other.records :=
      (personal _ _ _ _ _ _ ld _).mpr (.inl ⟨death,rfl⟩)
    have truth : Delay.together [(deathRow e bond).ground.applies bond.key seen,
        (deathRow e bond).happened.atTime seen] = some true := by
      simp [deathRow,Ground.applies,personalProof,proved,Delay.together]
    have m0 := covered out (deathRow e bond) cut seen ((same _).mpr mem) rfl clock truth m left
    have n0 := covered other (deathRow e bond) cut seen mem rfl clock truth n right
    exact ⟨m0.trans n0.symm,fun _ => m0⟩
  by_cases ended : r.ended cut seen = .ok true
  · obtain ⟨clock,proved⟩ := endFacts _ _ _ ended
    have ordinary := noSuccessor _ _ _ _ _ _ _ ended l
    have mem : endRow r bond.key noOther ∈ out.records :=
      (liquidated _ _ _ _ _ _ _ dl _).mpr (.inl ⟨ended,rfl⟩)
    have truth : Delay.together [(endRow r bond.key noOther).ground.applies bond.key seen,
        (endRow r bond.key noOther).happened.atTime seen] = some true := by
      simp [endRow,Ground.applies,ordinary,proved,Delay.together]
    have m0 := covered out (endRow r bond.key noOther) cut seen mem rfl clock truth m left
    have n0 := covered other (endRow r bond.key noOther) cut seen ((same _).mp mem) rfl clock truth n right
    exact ⟨m0.trans n0.symm,fun _ => m0⟩
  rw [inactiveEnd _ _ _ _ _ _ _ dl ended,inactiveDeath _ _ _ _ _ _ d death] at left
  rw [inactiveDeath _ _ _ _ _ _ ld death,inactiveEnd _ _ _ _ _ _ _ l ended] at right
  exact ⟨Except.ok.inj (left.symm.trans right),fun h => False.elim (h.elim death ended)⟩

end Obligations.Audit.BookEnding
