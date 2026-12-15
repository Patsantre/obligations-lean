import Audit.BookEarlySaleInterest
namespace Obligations.Audit.BookRuleClosure
open BookEarlySale Damages.DefaultInterest CurrencyClause
open BookFill (dueBase)
set_option maxRecDepth 1000
set_option maxHeartbeats 300000

def raw (n : Nat) : Accrued :=
  match n with
  | 0 => ⟨some 2,some 3,3,0⟩
  | t+1 => ⟨some 2,some 4,InterestForUse.add 3 (InterestForUse.dailyAmount (t+1) 3650 .common),0⟩

variable (e : Edit)

abbrev Step := Nat → Accrued → Except (Damages.DefaultInterest.Issue String) (ForInStep Accrued)

def two : Accrued := ⟨some 2,some 2,2,0⟩

theorem days (f : Step) (n : Nat)
    (a : f 2 {} = .ok (.yield two))
    (b : f 3 two = .ok (.yield (raw 0)))
    (c : f 4 (raw 0) = .ok (if n = 0 then .done (raw 0) else .yield (raw n))) :
    forIn [2:5] ({} : Accrued) f = .ok (raw n) := by
  simp only [forIn,Std.Range.forIn,Std.Range.forIn.loop,show ¬ 2 ≥ 5 by decide,
    show ¬ 3 ≥ 5 by decide,show ¬ 4 ≥ 5 by decide,show 5 ≥ 5 by decide,if_false,if_true,
    a,b,c,bind,Except.bind,pure,Except.pure]
  cases n <;> rfl

theorem window (b : Account String String) (t : Surety.Moment) (n : Nat)
    (hd : b.hasDelay t t = .ok true)
    (first : b.ref.occurred.day = 2)
    (last : min t.day (b.shorterThrough.getD t.day) = 4)
    (rounding : b.rounding = .exact)
    (full : b.baseDuringDelay = none)
    (d2 : b.incident.breachOn 2 = some 2000)
    (d3 : b.incident.breachOn 3 = some 1000)
    (d4 : b.incident.breachOn 4 = dueBase n)
    (r2 : b.incident.responsibleOn 2 = .liable)
    (r3 : b.incident.responsibleOn 3 = .liable)
    (r4 : b.incident.responsibleOn 4 = .liable)
    (c2 : b.charge 2 2000 false = .ok 2)
    (c3 : b.charge 3 1000 false = .ok 1)
    (c4 : ∀ x, b.charge 4 x false = .ok (InterestForUse.dailyAmount x 3650 .common)) :
    b.accrued t t = (raw n).close .exact := by
  unfold Account.accrued
  dsimp only
  rw [hd,first,last,rounding]
  rw [days _ n]
  · rfl
  · rw [d2,r2]
    simp only [Account.eligibleBase,full,Option.getD,bind,Except.bind,pure,Except.pure,c2]
    rfl
  · rw [d3,r3]
    simp only [Account.eligibleBase,full,Option.getD,bind,Except.bind,pure,Except.pure,c3]
    rfl
  rw [d4,r4]
  cases n with
  | zero => rfl
  | succ x =>
    simp only [Account.eligibleBase,full,dueBase,Option.getD,bind,Except.bind,pure,Except.pure,c4]
    rfl

theorem snapshot : assess e = (raw (e.face-1100)).close .exact := by
  apply window (account e) cutDay (e.face-1100)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [show (account e).incident.breachOn = opening e from rfl]
    exact (bases e).2.2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · intro x; rfl

theorem tariff (a : Accrued) :
    (BookSanctions.hearing (bill e a)).checkTariff (BookSanctions.tariff (bill e a))
      (BookSanctions.file (bill e a)) = .ok () := by
  let h := BookSanctions.hearing (bill e a)
  let t := BookSanctions.tariff (bill e a)
  have adm : PenaltyConsistency.model.admissible (h.tariffAssessment t) :=
    ⟨rfl,⟨2000,rfl⟩,rfl⟩
  obtain ⟨o,w⟩ := PenaltyConsistency.penalty_realizable _ adm
  have q := (PenaltyConsistency.accrual_witness_iff _ adm o).mp w
  change t.toHistory.accrualOn h.ref.occurred.day = .ok o at q
  have same : o = some h.assessment.history.accrued := w.1.1
  change h.checkTariff t _ = _
  unfold CourtOffsetConsistency.Hearing.checkTariff
  dsimp only
  rw [q,same]
  rfl

theorem standard (b : Account String String) (f : Damages.File String String) (t : Surety.Moment)
    (scope : (b.ref != f.ref || b.currency != f.market.currency) = false)
    (chrono : t.before t = false) (complete : f.completeThrough.before t = false)
    (hd : b.hasDelay t t = .ok true) :
    b.price f {} t t =
      ((b.accrued t t).bind (fun v => .ok (⟨v,v.amount⟩ : Priced))).bind Except.ok := by
  unfold Account.price
  dsimp only
  rw [hd,scope,chrono,complete]
  rfl

theorem price (a : Accrued) :
    (account e).price (BookSanctions.file (bill e a)) {} cutDay cutDay =
      ((assess e).bind (fun v => .ok (⟨v,v.amount⟩ : Priced))).bind Except.ok := standard _ _ _ rfl rfl rfl rfl

theorem exactCheck (a : Accrued) : verified e a ↔ assess e = .ok a := by
  refine ⟨And.left,fun h => ⟨h,tariff e a,?_⟩⟩
  rw [price,h]
  rfl

end Obligations.Audit.BookRuleClosure
