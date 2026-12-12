import Audit.TraceGrid
import Audit.ArrivalGrid

namespace Obligations.Audit.SeriesGrid
open ClaimTransfer ClaimTransfer.Defences NoticeScenarios NoticeGrid PostingGrid
open Surety (Moment)
variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]
variable (ts : List Moment) (c : Series K P I) (cut : Moment)

def prior (stamp : Moment) :=
  {c with base := {c.base with payments := c.base.payments.filter (fun r => r.time.before stamp)}}

def dates : List Moment :=
  match c.movesThrough cut with
  | .error _ => []
  | .ok ps =>
    match ps.getLast? with
    | none => []
    | some p => TraceGrid.stamps (prior c p.proposal.move.effective) p.proposal.move.effective

def last (ns : List (Notice K P)) : Except Issue (LedgerGrid.State c) := do
  let moves ← c.movesThrough cut
  let some p := moves.getLast? | return {account := Account.opening c.base.claim}
  let stamp := p.proposal.move.effective
  (replaceLetters (prior c stamp) ns).atTime stamp

theorem eq_last (ns : List (Notice K P)) :
    (replaceLetters c ns).lastMoveState cut = last c cut ns := by rfl

variable {xs ys : List (Notice K P)}

theorem final_state (r : Related ts xs ys) (all : ∀ t ∈ dates c cut, t ∈ ts) :
    (replaceLetters c xs).lastMoveState cut = (replaceLetters c ys).lastMoveState cut ∧
      ∀ s, (replaceLetters c ys).lastMoveState cut = .ok s → Covered ts s := by
  rw [eq_last,eq_last]
  unfold last
  unfold dates at all
  cases h : c.movesThrough cut with
  | error _ => simp [bind,Except.bind]
  | ok ps =>
    rw [h] at all
    simp only [bind,Except.bind,pure,Except.pure]
    cases e : ps.getLast? with
    | none => simp [Covered]
    | some p =>
      simp only [e] at all
      exact TraceGrid.account ts (prior c p.proposal.move.effective) r _ all

theorem advice (r : Related ts xs ys) (all : ∀ t ∈ dates c cut, t ∈ ts) (time : cut ∈ ts) :
    (replaceLetters c xs).adviceAt cut = (replaceLetters c ys).adviceAt cut := by
  obtain ⟨eq,ok⟩ := final_state ts c cut r all
  have same : (replaceLetters c xs).possibleAdviceAt cut =
      (replaceLetters c ys).possibleAdviceAt cut := by
    unfold Series.possibleAdviceAt
    rw [eq]
    cases h : (replaceLetters c ys).lastMoveState cut with
    | error _ => simp [bind,Except.bind]
    | ok s => exact instructions ts r c cut time _ (ok s h)
  unfold Series.adviceAt
  rw [same]

theorem dates_equal (r : Related ts xs ys) (all : ∀ t ∈ dates c cut, t ∈ ts)
    (time : cut ∈ ts) (file : Record K P) (aware : ∀ a ∈ file.awareness, a.learnedOfCompletion ∈ ts)
    (g : Moment) (ground : g ∈ ts) :
    (originalNoticeDates (replaceLetters c xs) cut file).map (fun d => d.admits g) =
    (originalNoticeDates (replaceLetters c ys) cut file).map (fun d => d.admits g) := by
  obtain ⟨eq,ok⟩ := final_state ts c cut r all
  have same : (replaceLetters c xs).transfersAt cut = (replaceLetters c ys).transfersAt cut := by
    unfold Series.transfersAt
    rw [eq]
    rfl
  unfold originalNoticeDates
  rw [same]
  cases h : (replaceLetters c ys).transfersAt cut with
  | error _ => simp [bind,Except.bind,Except.mapError]
  | ok ss =>
    have eff : ∀ s ∈ ss, s.proposal.move.effective ∈ ts := by
      cases hl : (replaceLetters c ys).lastMoveState cut with
      | error _ => simp [Series.transfersAt,hl,bind,Except.bind] at h
      | ok state =>
        simp [Series.transfersAt,hl,bind,Except.bind,pure,Except.pure] at h
        subst ss
        exact fun s m => ok state hl s (List.mem_filter.mp m).1
    have pair := ArrivalGrid.paired ts g r c file cut time ground aware ss eff
    simp only [Except.mapError,bind,Except.bind,pure,Except.pure]
    cases l : arrivals (replaceLetters c xs) ss file cut <;>
      cases k : arrivals (replaceLetters c ys) ss file cut <;>
      rw [l,k] at pair <;> cases pair
    · rfl
    · exact congrArg Except.ok (ArrivalGrid.admits g (by assumption))

end Obligations.Audit.SeriesGrid
