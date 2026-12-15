import Audit.ChainFlow

namespace Obligations.Audit.Timeline
open ClaimTransfer LedgerGrid SeriesOpening
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (c : Series String P I)

theorem factor (p : NextTransfer String P) (ps : List (NextTransfer String P)) (rs : List (Row String P I))
    (s : State c) (ok : ∀ r ∈ rs, r.time.before p.proposal.move.effective = false) :
    resumeFrom c (p :: ps) rs s =
      (c.applyMove s p >>= resumeFrom c ps rs) := by
  cases h : c.applyMove s p with
  | error why =>
    have step : move c p s = .error why := by rw [move,h]; rfl
    cases rs with
    | nil => simp only [resumeFrom,List.forIn.loop,pure,Except.pure,bind,Except.bind,step]
    | cons r rs =>
      have span := spanStart (fun x : NextTransfer String P => !r.time.before x.proposal.move.effective) p ps (by simp [ok r (.head _)])
      rw [resumeFrom,List.forIn.loop]
      simp only [process,span,List.forIn.loop,step,bind,Except.bind]
  | ok next =>
    have step : move c p s = .ok (.yield next) := by rw [move,h]; rfl
    rw [FileFlow.ok_bind]
    cases rs with
    | nil => simp only [resumeFrom,List.forIn.loop,pure,Except.pure,bind,Except.bind,step]
    | cons r rs =>
      have eq : process c r ⟨p :: ps,s⟩ = process c r ⟨ps,next⟩ := by
        have span := spanStart (fun x : NextTransfer String P => !r.time.before x.proposal.move.effective) p ps (by simp [ok r (.head _)])
        unfold process
        simp only [span,List.forIn.loop,step,bind,Except.bind]
      simp only [resumeFrom,List.forIn.loop,eq]

theorem spanAppend {α : Type} (f : α → Bool) (xs ys : List α) (no : ∀ y ∈ ys, f y = false) :
    (xs ++ ys).span f = ((xs.span f).1,(xs.span f).2 ++ ys) ∧
    ∀ x ∈ (xs.span f).2, x ∈ xs := by
  induction xs with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,by simp [List.span,List.span.loop]⟩
    | cons y ys => simp [List.span,List.span.loop,no y (.head _)]
  | cons x xs ih =>
    cases h : f x with
    | false => simp [List.span,List.span.loop,h]
    | true =>
      rw [List.cons_append,spanStart _ _ _ h,spanStart _ _ _ h,ih.1]
      exact ⟨rfl,fun _ m => List.mem_cons_of_mem _ (ih.2 _ m)⟩

theorem joinRuns (xs ys : List (NextTransfer String P)) (rs us : List (Row String P I))
    (s : State c) (left : ∀ p ∈ xs, ∀ r ∈ us, r.time.before p.proposal.move.effective = false)
    (right : ∀ r ∈ rs, ∀ p ∈ ys, r.time.before p.proposal.move.effective = true) :
    resumeFrom c (xs ++ ys) (rs ++ us) s =
      (resumeFrom c xs rs s >>= resumeFrom c ys us) := by
  induction rs generalizing xs s with
  | nil =>
    rw [List.nil_append]
    induction xs generalizing s with
    | nil => rfl
    | cons p xs ih =>
      rw [List.cons_append,factor c p _ _ _ (left p (.head _)),factor c p xs [] s (by simp)]
      cases c.applyMove s p with
      | error => rfl
      | ok a => exact ih a (fun x m => left x (List.mem_cons_of_mem _ m))
  | cons r rs ih =>
    let f := fun p : NextTransfer String P => !r.time.before p.proposal.move.effective
    have splitAt := spanAppend f xs ys (fun y m => by simp [f,right r (.head _) y m])
    have rest := fun b => ih (xs.span f).2 b ( fun p m => left p (splitAt.2 p m))
      (fun a m => right a (List.mem_cons_of_mem _ m))
    dsimp only [f] at splitAt rest
    rw [List.cons_append,resumeFrom,resumeFrom,List.forIn.loop,List.forIn.loop]
    simp only [process,splitAt.1]
    cases h : List.forIn.loop (move c) (xs.span f).1 s with
    | error => dsimp only [f] at h; simp only [h,bind,Except.bind]
    | ok a =>
      dsimp only [f] at h
      cases e : c.post a r with
      | error => simp only [h,e,bind,Except.bind]
      | ok b =>
        simp only [h,e,bind,Except.bind,pure,Except.pure]
        exact rest b

end Obligations.Audit.Timeline
