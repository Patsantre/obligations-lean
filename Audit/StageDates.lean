import Audit.MoveDates
import Audit.RunInvariant

namespace Obligations.Audit.StageDates
open ClaimTransfer LedgerGrid PostingGrid MoveDates
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (c : Series String P I)

theorem rows (ts : List Moment) (rs : List (Row String P I)) (s b : Cursor c)
    (prior : Good ts c s) (ok : List.forIn.loop (process c) rs s = .ok b) : Good ts c b := by
  induction rs generalizing s with
  | nil => cases ok; exact prior
  | cons r rs ih =>
    let _pair := s.fst.span (fun x => !r.time.before x.proposal.move.effective)
    have both := span ts prior.1 (fun x => !r.time.before x.proposal.move.effective)
    rw [List.forIn.loop] at ok
    cases h : List.forIn.loop (move c) _pair.1 s.snd with
    | error =>
      dsimp only [_pair] at h
      simp [process,h,bind,Except.bind] at ok
    | ok a =>
      have valid := moved ts c _ both.1 _ _ prior.2 h
      dsimp only [_pair] at h
      cases p : c.post a r with
      | error => simp [process,h,p,bind,Except.bind] at ok
      | ok next =>
        simp only [process,h,p,bind,Except.bind,pure,Except.pure] at ok
        have flow := (SeriesFlow.post c a next r p).1
        exact ih ⟨_pair.2,next⟩ ⟨both.2,fun x m => valid x (flow ▸ m)⟩ ok

theorem atTime (t : Moment) (s : State c) (ok : c.atTime t = .ok s) :
    ∀ x ∈ s.stages, t.before x.proposal.move.effective = false := by
  rw [eq_compute] at ok
  unfold compute at ok
  obtain ⟨ps,h,u⟩ := (FileFlow.bind_ok ..).mp ok
  obtain ⟨rs,_,v⟩ := (FileFlow.bind_ok ..).mp u
  obtain ⟨cur,pay,z⟩ := (FileFlow.bind_ok ..).mp v
  obtain ⟨_,finish,eq⟩ := (FileFlow.bind_ok ..).mp z
  cases eq
  let ts := ps.map (·.proposal.move.effective)
  have prior : Good ts c ⟨ps,SeriesOpening.start c⟩ :=
    ⟨fun p m => List.mem_map.mpr ⟨p,m,rfl⟩,by simp [Covered,SeriesOpening.start]⟩
  have good := rows c ts rs _ cur prior pay
  have last := moved ts c _ good.1 _ _ good.2 finish
  intro x m
  obtain ⟨p,mem,stamp⟩ := List.mem_map.mp (last x m)
  rw [← stamp]
  exact visible c t ps h p mem

theorem lastMove (t : Moment) (s : State c) (ok : c.lastMoveState t = .ok s) :
    IdentityFlow.exactStage s ∧ ∀ x ∈ s.stages, t.before x.proposal.move.effective = false := by
  unfold Series.lastMoveState at ok
  obtain ⟨ps,h,u⟩ := (FileFlow.bind_ok ..).mp ok
  split at u
  · rename_i last e
    let d := last.proposal.move.effective
    let atMove := {c with base := {c.base with payments := c.base.payments.filter (fun r => r.time.before d)}}
    have le : t.before d = false := visible c t ps h last (lastMember e)
    refine ⟨RunInvariant.identity atMove d s u,?_⟩
    intro x m
    have earlier := atTime atMove d s u x m
    simp [Moment.before] at earlier le ⊢
    omega
  cases u
  exact ⟨Or.inl rfl,by simp⟩

end Obligations.Audit.StageDates
