import Audit.LedgerGrid
import Audit.SeriesFlow
import Audit.MoveBound

namespace Obligations.Audit.SeriesBound
open ClaimTransfer StageBound LedgerGrid
open Surety (Moment)
variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]
variable (c : Series K P I)

theorem moves (ps : List (NextTransfer K P)) (s b : State c) (prior : Bound s)
    (ok : List.forIn.loop (move c) ps s = .ok b) : Bound b := by
  induction ps generalizing s with
  | nil => cases ok; exact prior
  | cons p ps ih =>
    cases h : c.applyMove s p with
    | error => simp [List.forIn.loop,move,h,bind,Except.bind] at ok
    | ok a =>
      rw [List.forIn.loop] at ok
      simp only [move,h,bind,Except.bind,pure,Except.pure] at ok
      exact ih _ (MoveBound.move c s a p prior h) ok

theorem rows (rs : List (Row K P I)) (s b : Cursor c) (prior : Bound s.snd)
    (ok : List.forIn.loop (process c) rs s = .ok b) : Bound b.snd := by
  induction rs generalizing s with
  | nil => cases ok; exact prior
  | cons r rs ih =>
    let _pair := s.fst.span (fun x => !r.time.before x.proposal.move.effective)
    rw [List.forIn.loop] at ok
    cases h : List.forIn.loop (move c) _pair.1 s.snd with
    | error =>
      dsimp only [_pair] at h
      simp [process,h,bind,Except.bind] at ok
    | ok a =>
      have valid := moves c _pair.1 _ _ prior h
      dsimp only [_pair] at h
      cases p : c.post a r with
      | error => simp [process,h,p,bind,Except.bind] at ok
      | ok next =>
        simp only [process,h,p,bind,Except.bind,pure,Except.pure] at ok
        have flow := SeriesFlow.post c a next r p
        exact ih ⟨_pair.2,next⟩ (payment _ _ valid flow.1 flow.2) ok

theorem atTime (t : Moment) (b : State c) (ok : c.atTime t = .ok b) : Bound b := by
  rw [eq_compute] at ok
  unfold compute at ok
  obtain ⟨ps,_,h⟩ := (FileFlow.bind_ok ..).mp ok
  obtain ⟨rs,_,h⟩ := (FileFlow.bind_ok ..).mp h
  obtain ⟨cur,step,h⟩ := (FileFlow.bind_ok ..).mp h
  obtain ⟨_,last,e⟩ := (FileFlow.bind_ok ..).mp h
  cases e
  exact moves c _ _ _ (rows c rs _ cur (by simp [Bound,accepted,Account.opening]) step) last

theorem lastMove (t : Moment) (b : State c) (ok : c.lastMoveState t = .ok b) : Bound b := by
  unfold Series.lastMoveState at ok
  obtain ⟨ps,_,h⟩ := (FileFlow.bind_ok ..).mp ok
  split at h
  · rename_i last _
    let stamp := last.proposal.move.effective
    let atMove := {c with base := {c.base with payments := c.base.payments.filter (fun r => r.time.before stamp)}}
    exact atTime atMove stamp b h
  cases h
  simp [Bound,accepted,Account.opening]

theorem transfers (t : Moment) (x : Stage K P) (xs : List (Stage K P))
    (ok : c.transfersAt t = .ok (x :: xs)) :
    x.quantity ≤ c.base.claim.quantity ∧ ∀ y ∈ x :: xs, y.byIdentity ≤ x.quantity := by
  unfold Series.transfersAt at ok
  obtain ⟨b,h,e⟩ := (FileFlow.bind_ok ..).mp ok
  have bound := lastMove c t b h
  have eq : accepted b.stages = x :: xs := Except.ok.inj e
  unfold Bound at bound
  rw [eq] at bound
  exact ⟨bound.1,fun y m => Nat.le_trans (bound.2.2 y m)
    (Nat.le_trans (Nat.le_add_left _ _) bound.2.1)⟩

end Obligations.Audit.SeriesBound
