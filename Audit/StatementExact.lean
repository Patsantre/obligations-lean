import Audit.GrantExact
import Audit.UnassignedRetention

namespace Obligations.Audit.StatementExact
open AssignedExecution AssignedCoverage AssignedSlices
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : AssignedBar.Input P I) (o : AssignedSetoff.Result P)
variable (date : AssignedBar.delivered a) (run : AssignedBar.produced a o)

theorem noGrant (d : Discharge.Duty String P)
    (snap : a.history.price.snapshot a.cut = .ok (none,d)) :
    o.ledger.entries = [] ∧ o.retained = 0 := by
  obtain ⟨cut,g,e,delivery,saved,withinPart⟩ :=
    AssignedSetoff.assessed_grant a.history.price a.history.other a.history.basis a.history.notice
      a.reading.1 a.history.awareness a.reading.2 o run
  cases Option.some.inj (date.1.symm.trans delivery)
  rw [snap] at saved
  cases Except.ok.inj saved
  constructor
  · rcases withinPart with empty | ⟨_,_,_,bad,_⟩
    · exact empty
    contradiction
  obtain ⟨t,state,arrival,observed,_,_,_,_,_,kept,_⟩ :=
    AssignedSetoff.assessed_on a.history.price a.history.other a.history.basis a.history.notice
      a.reading.1 a.history.awareness a.reading.2 o run
  cases Option.some.inj (date.1.symm.trans arrival)
  exact kept.trans (UnassignedRetention.zero _ _ _ (a.history.price.snapshot_trace _ _ _ snap).1 observed)

theorem unassigned (d : Discharge.Duty String P)
    (snap : a.history.price.snapshot a.cut = .ok (none,d))
    (n pre buyer seller : Nat) (full : priceRead a o = .ok n)
    (early : slice a o 0 0 = .ok pre) (sold : slice a o 0 (face a) = .ok buyer)
    (own : slice a o (face a) (face a) = .ok seller) :
    pre = 0 ∧ buyer = o.holderRemaining ∧ seller = o.retained ∧ n = buyer + seller := by
  have valid := (AssignedExecution.exact a o date).mpr run
  obtain ⟨c,h,plain,_⟩ := observed a o date valid n full
  obtain ⟨_,_,fr,_⟩ := valid.2
  have zero (l v : Nat) (ok : slice a o l l = .ok v) : v = 0 := by
    unfold slice Setoff.Result.remaining at ok
    rw [fr.1] at ok
    have eq := part _ _ _ _ _ h plain (by rw [date.2]; simp [Moment.before]) l l v ok
    simpa [rest] using eq
  have z := zero _ _ early
  have z' := zero _ _ own
  have retained := (noGrant a o date run d snap).2
  have total := JournalExact.balance a o date run n full
  have sum := parts a o date valid 0 _ n pre buyer seller (Nat.zero_le _) (Nat.le_refl _) full early sold own
  exact ⟨z,by omega,by omega,by omega⟩

theorem statement (s : Statement) (ok : AssignedSlices.read a o = .ok s) :
    s.before = 0 ∧ s.holder = o.holderRemaining ∧ s.retained = o.retained ∧
      s.total = s.holder + s.retained := by
  unfold AssignedSlices.read at ok
  cases snap : a.history.price.snapshot a.cut with
  | error => simp [snap,bind,Except.bind,Except.mapError] at ok
  | ok pair =>
    obtain ⟨g,d⟩ := pair
    let p := range a g
    cases t : priceRead a o with
    | error => simp [snap,t,bind,Except.bind,Except.mapError] at ok
    | ok total =>
      cases u : slice a o 0 p.lo with
      | error => simp [snap,t,u,bind,Except.bind,Except.mapError] at ok
      | ok before =>
        cases v : slice a o p.lo p.hi with
        | error => simp [snap,t,u,v,bind,Except.bind,Except.mapError] at ok
        | ok holder =>
          cases w : slice a o p.hi (face a) with
          | error => simp [snap,t,u,v,w,bind,Except.bind,Except.mapError] at ok
          | ok retained =>
            simp [snap,t,u,v,w,bind,Except.bind,Except.mapError,pure,Except.pure] at ok
            subst s
            cases g with
            | none => exact unassigned a o date run d snap _ _ _ _ t u v w
            | some grant => exact GrantExact.balance a o date run grant d snap _ _ _ _ t u v w

end Obligations.Audit.StatementExact
