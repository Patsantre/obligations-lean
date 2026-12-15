import Audit.MoveCount
import Audit.LastWindow

namespace Obligations.Audit.MoveReplay
open ClaimTransfer MoveHead MoveSchedule FileFlow MoveInventory MoveTrail MoveCount
open Surety (Moment)
variable {P I : Type} [DecidableEq P]
variable (c : Series String P I) (cut d : Moment)

def within (s : Data P) := MoveDates.seen d (s.snd.snd.map Prod.snd)

theorem back (x : Deal P) (s b : Data P)
    (ok : collectStep c cut x s = .ok (.yield b)) (all : within d b) :
    within d s ∧ (x.proposal.move.right = c.base.claim.id → cut.before x.proposal.move.effective = false →
      d.before x.proposal.move.effective = false) := by
  simp only [collectStep] at ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨all,by intro eq le; simp [eq,le] at h⟩
  repeat' first | split at ok | contradiction | cases ok
  · refine ⟨all,?_⟩
    rename_i prev lookup same
    intro _ _
    have eq : prev = x := by simpa using same
    subst prev
    exact all x (stored _ _ _ lookup)
  all_goals exact ⟨fun y m => all y (.tail _ m),fun _ _ => all x (.head _)⟩

theorem replay (xs : List (Deal P)) (s b : Data P) (le : cut.before d = false)
    (ok : gather c cut xs s = .ok b) (all : within d b) :
    within d s ∧ gather c d xs s = .ok b := by
  induction xs generalizing s with
  | nil => cases ok; exact ⟨all,rfl⟩
  | cons x xs ih =>
    rw [gather,List.forIn.loop] at ok
    obtain ⟨step,h,e⟩ := (bind_ok ..).mp ok
    cases step with
    | done =>
      simp only [collectStep] at h
      repeat' first | split at h | contradiction | cases h
    | yield a =>
      obtain ⟨seen,rest⟩ := ih a e
      obtain ⟨prior,visible⟩ := back c cut d x s a h seen
      have eq : collectStep c d x s = collectStep c cut x s := by
        by_cases right : x.proposal.move.right = c.base.claim.id
        · have date : d.before x.proposal.move.effective = cut.before x.proposal.move.effective := by
            cases lt : cut.before x.proposal.move.effective with
            | false => exact visible right lt
            | true => simp [Moment.before] at le lt ⊢; omega
          simp only [collectStep,date]
        simp [collectStep,right]
      refine ⟨prior,?_⟩
      rw [gather,List.forIn.loop,eq,h,ok_bind]
      exact rest

theorem sameRows (s : Data P) (xs ys : List (Record P)) (le : cut.before d = false)
    (valid : Valid c s) (timed : MoveDates.timed c s) (all : MoveDates.seen d ((roster c s).map Prod.snd))
    (short : rowsThrough c.base.claim.id c.base.opening d s.snd.fst = .ok xs)
    (long : rowsThrough c.base.claim.id c.base.opening cut s.snd.fst = .ok ys) : xs = ys := by
  refine OpeningRows.unique _ _
    (VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ short)
    (VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ long) ?_
  intro r
  rw [VisiblePayments.exact _ _ _ _ _ _ short,VisiblePayments.exact _ _ _ _ _ _ long]
  constructor
  · rintro ⟨m,eq,lt,op⟩
    exact ⟨m,eq,by simp [Moment.before] at le lt ⊢; omega,op⟩
  rintro ⟨m,eq,_,op⟩
  refine ⟨m,eq,?_,op⟩
  rw [(timed r m).1]
  exact all _ (stored _ _ _ (valid.2 r m).1)

theorem sameMoves (ps qs : List (Deal P)) (last : Deal P)
    (long : c.movesThrough cut = .ok ps) (endAt : ps.getLast? = some last)
    (short : c.movesThrough last.proposal.move.effective = .ok qs) : ps = qs := by
  have le := MoveDates.visible c cut ps long last (MoveDates.lastMember endAt)
  have late : cut.before c.base.proposal.move.effective = false := by
    cases e : cut.before c.base.proposal.move.effective with
    | false => rfl
    | true =>
      have h := shape c cut ps long
      rw [if_pos e] at h
      rw [h] at endAt
      contradiction
  obtain ⟨s,rs,out,run,rows,loop,size,rfl⟩ := decompose c cut ps late long
  obtain ⟨a,rfl,front,completeList⟩ := MoveCount.complete c cut s rs out run rows loop size
  have eq : last = a.fst := by
    obtain ⟨tail,e⟩ := front.head
    rw [e,lastReverse] at endAt
    exact (Option.some.inj endAt).symm
  subst last
  have all : MoveDates.seen a.fst.proposal.move.effective ((roster c s).map Prod.snd) :=
    fun p m => front.latest p (completeList p m)
  have before : a.fst.proposal.move.effective.before c.base.proposal.move.effective = false :=
    all (initial c) (.head _)
  obtain ⟨s',rs',out',run',rows',loop',_,rfl⟩ := decompose c _ qs before short
  have replayed := (replay c _ _ _ _ _ le run (fun p m => all p (.tail _ m))).2
  cases Except.ok.inj (replayed.symm.trans run')
  have valid := gatherValid c cut _ _ _ (by simp [Valid]) run
  have timed := MoveDates.records c cut _ _ _ (by simp [MoveDates.timed]) run
  cases sameRows c cut _ s rs' rs le valid timed all rows' rows
  rw [Except.ok.inj (loop.symm.trans loop')]

end Obligations.Audit.MoveReplay
