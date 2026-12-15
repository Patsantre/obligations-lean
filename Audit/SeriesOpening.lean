import Audit.LedgerGrid

namespace Obligations.Audit.SeriesOpening
open ClaimTransfer LedgerGrid
open Surety (Moment)
variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]

theorem spanStart {α : Type} (p : α → Bool) (x : α) (xs : List α)
    (ok : p x = true) :
    (x::xs).span p = (x :: (xs.span p).1,(xs.span p).2) := by
  have aux (ys acc : List α) :
      List.span.loop p ys (acc ++ [x]) =
        (x :: (List.span.loop p ys acc).1,(List.span.loop p ys acc).2) := by
    induction ys generalizing acc with
    | nil => simp [List.span.loop,List.reverse_append]
    | cons y ys ih =>
      rw [List.span.loop,List.span.loop]
      cases p y
      · simp [List.reverse_append]
      · exact ih (y::acc)
  unfold List.span
  rw [List.span.loop,ok]
  exact aux xs []

variable (c : Series K P I)

def resumeFrom (moves : List (NextTransfer K P)) (rows : List (Row K P I)) (s : State c) :
    Except Issue (State c) := do
  let cursor ← List.forIn.loop (process c) rows ⟨moves,s⟩
  let result ← List.forIn.loop (move c) cursor.fst cursor.snd
  return result

def start : State c := {account := Account.opening c.base.claim}
def first : NextTransfer K P := ⟨c.base.proposal,none⟩

def ready (rows : List (Row K P I)) : Bool :=
  match rows with
  | [] => true
  | r::_ => !r.time.before c.base.proposal.move.effective

theorem factor (moves : List (NextTransfer K P)) (rows : List (Row K P I))
    (ok : ready c rows = true) (next : State c)
    (run : c.applyMove (start c) (first c) = .ok next) :
    resumeFrom c (first c :: moves) rows (start c) = resumeFrom c moves rows next := by
  have step : move c (first c) (start c) = .ok (.yield next) := by
    rw [move,run]; rfl
  cases rows with
  | nil =>
    simp only [resumeFrom,List.forIn.loop,pure,Except.pure,bind,Except.bind,step]
  | cons r rs =>
    have eq : process c r ⟨first c :: moves,start c⟩ = process c r ⟨moves,next⟩ := by
      let p := fun x : NextTransfer K P => !r.time.before x.proposal.move.effective
      have span := spanStart p (first c) moves ok
      dsimp [p] at span
      unfold process
      simp only [span,List.forIn.loop,step,bind,Except.bind]
    simp only [resumeFrom,List.forIn.loop,eq]

def Begins (t : Moment) := ∃ moves rows, c.movesThrough t = .ok (first c :: moves) ∧
  c.base.paymentRows t = .ok rows ∧ ready c rows = true

theorem replay (t : Moment) (h : Begins c t) (next : State c)
    (run : c.applyMove (start c) (first c) = .ok next) :
    ∃ moves rows, c.movesThrough t = .ok (first c :: moves) ∧
      c.base.paymentRows t = .ok rows ∧ c.atTime t = resumeFrom c moves rows next := by
  obtain ⟨moves,rows,m,r,ok⟩ := h
  refine ⟨moves,rows,m,r,?_⟩
  rw [eq_compute,compute,m,r]
  exact factor c moves rows ok next run

def check (t : Moment) : Bool :=
  match c.movesThrough t, c.base.paymentRows t with
  | .ok (p::_), .ok rows => decide (p = first c) && ready c rows
  | _, _ => false

theorem checked (t : Moment) : check c t = true ↔ Begins c t := by
  unfold check Begins
  cases c.movesThrough t with
  | error _ => simp
  | ok ps => cases ps <;> cases c.base.paymentRows t <;> simp

theorem unchanged (ns : List (Notice K P)) (t : Moment) :
    Begins (NoticeScenarios.replaceLetters c ns) t ↔ Begins c t := by rfl

end Obligations.Audit.SeriesOpening
