import Audit.MoveSchedule

namespace Obligations.Audit.MoveDates
open ClaimTransfer MoveHead MoveSchedule FileFlow
open Surety (Moment)
variable {P I : Type} [DecidableEq P]
variable (c : Series String P I) (t : Moment)

def timed (s : Data P) :=
  ∀ r ∈ s.snd.fst, r.time = r.event.proposal.move.effective ∧
    c.base.proposal.move.effective.before r.time = true

theorem step (s : Data P) (x : Deal P) (out) (prior : timed c s)
    (ok : collectStep c t x s = .ok out) :
    ∃ b, out = .yield b ∧ timed c b := by
  simp only [collectStep] at ok
  repeat' first | split at ok | contradiction | cases ok
  all_goals
    refine ⟨_,rfl,?_⟩
    first | exact prior | skip
  intro r m
  rcases List.mem_cons.mp m with rfl | old
  · exact ⟨rfl,by simp_all⟩
  exact prior _ old

theorem records (xs : List (Deal P)) (s b : Data P) (prior : timed c s)
    (ok : gather c t xs s = .ok b) : timed c b := by
  induction xs generalizing s with
  | nil => cases ok; exact prior
  | cons x xs ih =>
    rw [gather,List.forIn.loop] at ok
    obtain ⟨_,h,e⟩ := (bind_ok ..).mp ok
    obtain ⟨a,rfl,good⟩ := step c t s x _ prior h
    exact ih a good e

def seen (xs : List (Deal P)) := ∀ p ∈ xs, t.before p.proposal.move.effective = false

theorem cons (x : Deal P) (xs : List (Deal P)) (le : t.before x.proposal.move.effective = false)
    (rest : seen t xs) : seen t (x :: xs) := by
  intro y m
  rcases List.mem_cons.mp m with rfl | old
  · exact le
  exact rest y old

variable (links : Children P)

theorem block (fuel i : Nat) (s b : Acc P) (h : seen t s.snd)
    (le : t.before s.fst.proposal.move.effective = false)
    (ok : Std.Range.forIn.loop (child links) fuel i links.length 1 s = .ok b) : seen t b.snd := by
  induction fuel generalizing i s with
  | zero =>
    rw [Std.Range.forIn.loop] at ok
    split at ok <;> cases ok <;> exact h
  | succ n ih =>
    rw [Std.Range.forIn.loop] at ok
    split at ok
    · cases ok; exact h
    obtain ⟨step,e,u⟩ := (bind_ok ..).mp ok
    simp only [child,pure,Except.pure] at e
    repeat' first | split at e | contradiction
    · cases e; cases u; exact h
    · rename_i _ _ x _ date _
      cases e
      have eq : x.proposal.move.effective = s.fst.proposal.move.effective := by simpa using date
      have visible : t.before x.proposal.move.effective = false := by rw [eq,le]
      exact ih (i+1) ⟨x,x :: s.snd⟩ (cons t x _ visible h) visible u

theorem roots (ps xs out : List (Deal P)) (h : seen t xs) (dates : seen t ps)
    (ok : List.forIn.loop (root links) ps xs = .ok out) : seen t out := by
  induction ps generalizing xs with
  | nil => cases ok; exact h
  | cons p ps ih =>
    rw [List.forIn.loop] at ok
    obtain ⟨_,e,u⟩ := (bind_ok ..).mp ok
    unfold root at e
    obtain ⟨a,step,eq⟩ := (bind_ok ..).mp e
    cases eq
    have le := dates p (.head _)
    exact ih _ (block t links links.length 0 ⟨p,p :: xs⟩ a (cons t _ _ le h) le step)
      (fun q m => dates q (.tail _ m)) u

theorem reverseMember {x : α} {xs : List α} (m : x ∈ xs.reverse) : x ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.reverse_cons] at m
    by_cases h : x = y
    · simp [h]
    have strip (zs : List α) (a : x ∈ zs ++ [y]) : x ∈ zs := by
      induction zs with
      | nil => simp [h] at a
      | cons z zs sub =>
        rcases List.mem_cons.mp a with eq | rest
        · simp [eq]
        exact List.mem_cons_of_mem _ (sub rest)
    exact List.mem_cons_of_mem _ (ih (strip _ m))

theorem lastMember {x : α} {xs : List α} (h : xs.getLast? = some x) : x ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    cases ys with
    | nil => cases h; exact .head _
    | cons z zs => exact List.mem_cons_of_mem _ (ih h)

theorem visible (xs : List (Deal P)) (ok : c.movesThrough t = .ok xs) : seen t xs := by
  cases le : t.before c.base.proposal.move.effective with
  | true =>
    have h := shape c t xs ok
    rw [if_pos le] at h
    simp [h,seen]
  | false =>
    obtain ⟨data,rs,out,run,order,loop,_,rfl⟩ := decompose c t xs le ok
    have correct := records c t _ _ _ (by simp [timed]) run
    have dates : seen t (rs.map Entry.event) := by
      intro p m
      obtain ⟨r,mem,rfl⟩ := List.mem_map.mp m
      obtain ⟨raw,_,visible,_⟩ := (VisiblePayments.exact _ _ _ _ _ _ order r).mp mem
      rw [← (correct r raw).1]
      exact visible
    have rev := roots t data.fst _ [] out (by simp [seen])
      (cons t ⟨c.base.proposal,none⟩ _ le dates) loop
    intro x m
    exact rev x (reverseMember m)

end Obligations.Audit.MoveDates
