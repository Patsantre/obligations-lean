import Audit.IdentityFlow

namespace Obligations.Audit.RunInvariant
open ClaimTransfer LedgerGrid SeriesOpening
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (c : Series String P I)

structure Invariant (prop : State c → Prop) : Prop where
  step : ∀ s b p, prop s → c.applyMove s p = .ok b → prop b
  payment : ∀ s b, prop s → b.stages = s.stages → AccountFlow.Paid s.account b.account → prop b

variable {prop : State c → Prop} (inv : Invariant c prop)

theorem moves (ps : List (NextTransfer String P)) (s b : State c) (prior : prop s)
    (ok : List.forIn.loop (move c) ps s = .ok b) : prop b := by
  induction ps generalizing s with
  | nil => cases ok; exact prior
  | cons p ps ih =>
    cases h : c.applyMove s p with
    | error => simp [List.forIn.loop,move,h,bind,Except.bind] at ok
    | ok a =>
      rw [List.forIn.loop] at ok
      simp only [move,h,bind,Except.bind,pure,Except.pure] at ok
      exact ih _ (inv.step s a p prior h) ok

theorem rows (rs : List (Row String P I)) (s b : Cursor c) (prior : prop s.snd)
    (ok : List.forIn.loop (process c) rs s = .ok b) : prop b.snd := by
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
      have valid := moves c inv _pair.1 _ _ prior h
      dsimp only [_pair] at h
      cases p : c.post a r with
      | error => simp [process,h,p,bind,Except.bind] at ok
      | ok next =>
        simp only [process,h,p,bind,Except.bind,pure,Except.pure] at ok
        have flow := SeriesFlow.post c a next r p
        exact ih ⟨_pair.2,next⟩ (inv.payment _ _ valid flow.1 flow.2) ok

theorem resume (ps : List (NextTransfer String P)) (rs : List (Row String P I))
    (s b : State c) (prior : prop s) (ok : resumeFrom c ps rs s = .ok b) : prop b := by
  unfold resumeFrom at ok
  obtain ⟨cur,step,h⟩ := (FileFlow.bind_ok ..).mp ok
  obtain ⟨_,last,e⟩ := (FileFlow.bind_ok ..).mp h
  cases e
  exact moves c inv _ _ _ (rows c inv rs ⟨ps,s⟩ cur prior step) last

theorem identity (t : Moment) (b : State c) (ok : c.atTime t = .ok b) :
    IdentityFlow.exactStage b := by
  rw [eq_compute] at ok
  unfold compute at ok
  obtain ⟨ps,_,h⟩ := (FileFlow.bind_ok ..).mp ok
  obtain ⟨rs,_,h⟩ := (FileFlow.bind_ok ..).mp h
  exact resume (c := c) (prop := IdentityFlow.exactStage)
    ⟨IdentityFlow.moveStep c,IdentityFlow.payment⟩ ps rs (start c) b (Or.inl rfl) h

end Obligations.Audit.RunInvariant
