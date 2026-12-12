import Audit.ArrivalLoop
import Audit.NoticeGrid

namespace Obligations.Audit.ArrivalGrid
open ClaimTransfer ClaimTransfer.Defences MomentGrid NoticeGrid ArrivalLoop
open Surety (Moment)
variable {K P I : Type} [DecidableEq K] [DecidableEq P]
variable (ts : List Moment) (g : Moment)

theorem read_same (p : Proposal K P) (i : Nat) (cut : Moment) (n : Notice K P)
    (u v : Log K P) (h : Same g u v) :
    Good g (ArrivalLoop.read p i cut n u) (ArrivalLoop.read p i cut n v) := by
  simp only [ArrivalLoop.read,bind,Except.bind,pure,Except.pure]
  repeat' first | exact Good.ok h | exact Good.fail _ | exact Good.ok (prepend g h _ _ _ _ _ _ rfl) | split

theorem learn_same (p : Proposal K P) (i : Nat) (a : Awareness K P) (n : Notice K P)
    (u v : Log K P) (h : Same g u v) :
    Good g (learn p i a n u) (learn p i a n v) := by
  simp only [learn,bind,Except.bind,pure,Except.pure]
  repeat' first | exact Good.ok h | exact Good.fail _ | exact Good.ok (prepend g h _ _ _ _ _ _ rfl) | split

theorem read_step (p : Proposal K P) (i : Nat) (cut : Moment)
    (eff : p.move.effective ∈ ts) (time : cut ∈ ts) (ground : g ∈ ts)
    {x y : Notice K P} (r : Similar ts x y) (u v : Log K P) (h : Same g u v) :
    Good g (ArrivalLoop.read p i cut x u) (ArrivalLoop.read p i cut y v) := by
  have eq := state ts r p cut time eff
  cases r with
  | same => exact read_same g p i cut _ u v h
  | moved n d sent =>
    have late : (later d p.move.effective).before g =
        (later (project ts d) p.move.effective).before g := by
      unfold later
      rw [(MomentGrid.compare ts d _ eff).1]
      split
      · rfl
      exact (MomentGrid.compare ts d _ ground).1.symm
    simp only [ArrivalLoop.read,eq,bind,Except.bind,pure,Except.pure]
    repeat' first | exact Good.ok h | exact Good.fail _ | exact Good.ok (prepend g h _ _ _ _ _ _ late) | split

theorem learn_step (p : Proposal K P) (i : Nat) (a : Awareness K P)
    (eff : p.move.effective ∈ ts) (time : a.learnedOfCompletion ∈ ts)
    {x y : Notice K P} (r : Similar ts x y) (u v : Log K P) (h : Same g u v) :
    Good g (learn p i a x u) (learn p i a y v) := by
  cases r with
  | same => exact learn_same g p i a _ u v h
  | moved n d sent =>
    have both := Similar.moved (ts := ts) {n with clearFutureDate := true} d sent
    have eq := state ts both p a.learnedOfCompletion time eff
    simp only [learn,bind,Except.bind,pure,Except.pure,(MomentGrid.compare ts d _ eff).1,
      (MomentGrid.compare ts d _ time).2,eq]
    repeat' first | exact Good.ok h | exact Good.fail _ | exact Good.ok (prepend g h _ _ _ _ _ _ rfl) | split

theorem letters_loop (f : Notice K P → Log K P → Step K P)
    (valid : ∀ x y, Similar ts x y → ∀ u v, Same g u v → Good g (f x u) (f y v))
    {xs ys : List (Notice K P)} (r : Related ts xs ys) (u v : Log K P) (h : Same g u v) :
    Paired g (List.forIn.loop f xs u) (List.forIn.loop f ys v) := by
  induction r generalizing u v with
  | nil => exact .ok h
  | @cons x y _ _ eq _ ih =>
    have step := valid x y eq u v h
    rw [List.forIn.loop,List.forIn.loop]
    cases left : f x u <;> cases right : f y v <;>
      rw [left,right] at step <;> cases step
    · exact .fail _
    · exact ih _ _ (by assumption)

variable {xs ys : List (Notice K P)}
theorem yield_pair {u v : Except Problem (Log K P)} (h : Paired g u v) :
    Good g (u.bind fun x => .ok (.yield x)) (v.bind fun x => .ok (.yield x)) := by
  cases h with
  | fail => exact .fail _
  | ok same => exact .ok same

theorem check_step (r : Related ts xs ys) (p : Proposal K P) (i : Nat) (cut : Moment)
    (eff : p.move.effective ∈ ts) (a : Awareness K P) (time : a.learnedOfCompletion ∈ ts)
    (u v : Log K P) (h : Same g u v) :
    Good g (check p i cut xs a u) (check p i cut ys a v) := by
  have paired := letters_loop ts g (learn p i a)
    (fun _ _ => learn_step ts g p i a eff time) r u v h
  unfold check
  split
  · split
    · exact .fail _
    exact yield_pair g paired
  · exact .ok h

theorem stage_step (r : Related ts xs ys) (file : Record K P) (cut : Moment)
    (time : cut ∈ ts) (ground : g ∈ ts)
    (aware : ∀ a ∈ file.awareness, a.learnedOfCompletion ∈ ts)
    (s : Nat × Stage K P) (eff : s.2.proposal.move.effective ∈ ts)
    (u v : Log K P) (h : Same g u v) :
    Good g (stage xs file cut s u) (stage ys file cut s v) := by
  obtain ⟨i,s⟩ := s
  have paired := letters_loop ts g (ArrivalLoop.read s.proposal i cut)
    (fun _ _ => read_step ts g s.proposal i cut eff time ground) r u v h
  simp only [stage,bind,Except.bind,pure,Except.pure]
  cases l : List.forIn.loop (ArrivalLoop.read s.proposal i cut) xs u <;>
    cases k : List.forIn.loop (ArrivalLoop.read s.proposal i cut) ys v <;>
    rw [l,k] at paired <;> cases paired
  · exact .fail _
  rename_i a b same
  have step := loop g (check s.proposal i cut xs) (check s.proposal i cut ys)
    file.awareness (fun z hz => check_step ts g r s.proposal i cut eff z (aware z hz)) a b same
  exact yield_pair g step

private theorem enum_mem {A : Type} (ls : List A) (i : Nat) (x : Nat × A)
    (h : x ∈ ls.enumFrom i) : x.2 ∈ ls := by
  induction ls generalizing i with
  | nil => cases h
  | cons a rest ih =>
    rw [List.enumFrom] at h
    cases h with
    | head => exact .head _
    | tail _ mem => exact .tail _ (ih _ mem)

open NoticeScenarios

theorem paired (r : Related ts xs ys) (c : Series K P I) (file : Record K P) (cut : Moment)
    (time : cut ∈ ts) (ground : g ∈ ts)
    (aware : ∀ a ∈ file.awareness, a.learnedOfCompletion ∈ ts)
    (ss : List (Stage K P)) (eff : ∀ s ∈ ss, s.proposal.move.effective ∈ ts) :
    Paired g (arrivals (replaceLetters c xs) ss file cut) (arrivals (replaceLetters c ys) ss file cut) := by
  have h := loop g (stage xs file cut) (stage ys file cut) ss.enum
    (fun s m => stage_step ts g r file cut time ground aware s (eff _ (enum_mem ss 0 s m)))
    [] [] ⟨Iff.rfl,Iff.rfl⟩
  rw [run,run]
  simp only [replaceLetters,bind,Except.bind,pure,Except.pure]
  cases l : List.forIn.loop (stage xs file cut) ss.enum [] <;>
    cases k : List.forIn.loop (stage ys file cut) ss.enum [] <;>
    rw [l,k] at h <;> cases h
  · exact .fail _
  · exact .ok (by assumption)

theorem survives_iff (xs : Log K P) :
    survives g (earliestTime xs) = true ↔ clear g xs := by
  rw [earliestTime,survivesFirstNotice]
  simp [clear]

theorem admits {u v : Log K P} (same : Same g u v) :
    (NoticeDates.mk (earliestTime (u.filter Arrival.certain)) (earliestTime u)).admits g =
    (NoticeDates.mk (earliestTime (v.filter Arrival.certain)) (earliestTime v)).admits g := by
  have all := Bool.eq_iff_iff.mpr ((survives_iff g u).trans (same.1.trans (survives_iff g v).symm))
  have sure := Bool.eq_iff_iff.mpr ((survives_iff g (u.filter Arrival.certain)).trans
    (same.2.trans (survives_iff g (v.filter Arrival.certain)).symm))
  simp only [NoticeDates.admits,all,sure]

variable [DecidableEq I]

theorem decision (r : Related ts xs ys) (c : Series K P I) (file : Record K P) (cut : Moment)
    (time : cut ∈ ts) (ground : g ∈ ts)
    (aware : ∀ a ∈ file.awareness, a.learnedOfCompletion ∈ ts)
    (eq : (replaceLetters c xs).transfersAt cut = (replaceLetters c ys).transfersAt cut)
    (eff : ∀ ss, (replaceLetters c ys).transfersAt cut = .ok ss →
      ∀ s ∈ ss, s.proposal.move.effective ∈ ts) :
    (originalNoticeDates (replaceLetters c xs) cut file).bind (fun d => d.admits g) =
    (originalNoticeDates (replaceLetters c ys) cut file).bind (fun d => d.admits g) := by
  unfold originalNoticeDates
  rw [eq]
  cases e : (replaceLetters c ys).transfersAt cut with
  | error _ => rfl
  | ok ss =>
    have h := paired ts g r c file cut time ground aware ss (eff ss e)
    simp only [Except.mapError,bind,Except.bind,pure,Except.pure]
    cases l : arrivals (replaceLetters c xs) ss file cut <;>
      cases k : arrivals (replaceLetters c ys) ss file cut <;>
      rw [l,k] at h <;> cases h
    · rfl
    · exact admits g (by assumption)

end Obligations.Audit.ArrivalGrid
