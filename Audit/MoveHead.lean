import Audit.FileFlow
import Obligations.SuccessiveNotice

namespace Obligations.Audit.MoveHead
open ClaimTransfer FileFlow
open Surety (Moment)
variable {P I : Type} [DecidableEq P]
abbrev Deal (P : Type) := NextTransfer String P
abbrev Children (P : Type) := List (String × Deal P)
abbrev Acc (P : Type) := MProd (Deal P) (List (Deal P))
variable (links : Children P) (first : Deal P)

def starts (xs : List (Deal P)) := ∃ tail, xs.reverse = first :: tail

theorem push (xs : List (Deal P)) (x : Deal P) (h : starts first xs) : starts first (x :: xs) := by
  obtain ⟨ys,e⟩ := h
  exact ⟨ys ++ [x],by simp [e]⟩

def child (_ : Nat) (s : Acc P) : Except Issue (ForInStep (Acc P)) := do
  match links.filter (·.1 == s.fst.proposal.id) with
  | [] => return .done ⟨s.fst,s.snd⟩
  | [(_,x)] =>
    if x.proposal.move.effective != s.fst.proposal.move.effective then .error .chronology
    else if x.proposal.move.fromParty != s.fst.proposal.move.toParty then .error .notSuccessive
    else .ok (.yield ⟨x,x :: s.snd⟩)
  | _ => throw .ambiguousOrder

def root (p : Deal P) (xs : List (Deal P)) :
    Except Issue (ForInStep (List (Deal P))) := do
  let out ← Std.Range.forIn [:links.length] (⟨p,p :: xs⟩ : Acc P) (child links)
  return .yield out.snd

private theorem children (fuel i : Nat) (s b : Acc P) (h : starts first s.snd)
    (ok : Std.Range.forIn.loop (child links) fuel i links.length 1 s = .ok b) :
    starts first b.snd := by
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
    · cases e; exact ih (i+1) ⟨_,_ :: s.snd⟩ (push first _ _ h) u

private theorem roots (ps xs out : List (Deal P)) (h : starts first xs)
    (ok : List.forIn.loop (root links) ps xs = .ok out) : starts first out := by
  induction ps generalizing xs with
  | nil => cases ok; exact h
  | cons p ps ih =>
    rw [List.forIn.loop] at ok
    obtain ⟨_,e,u⟩ := (bind_ok ..).mp ok
    unfold root at e
    obtain ⟨a,step,eq⟩ := (bind_ok ..).mp e
    cases eq
    exact ih _ (children links first links.length 0 ⟨p,p :: xs⟩ a (push first xs p h) step) u

private theorem list (ps out : List (Deal P))
    (ok : List.forIn.loop (root links) (first :: ps) [] = .ok out) : starts first out := by
  rw [List.forIn.loop] at ok
  obtain ⟨_,e,u⟩ := (bind_ok ..).mp ok
  unfold root at e
  obtain ⟨a,step,eq⟩ := (bind_ok ..).mp e
  cases eq
  exact roots links first ps _ _ (children links first links.length 0 ⟨first,[first]⟩ a ⟨[],rfl⟩ step) u

theorem shape (c : Series String P I) (t : Moment) (xs)
    (ok : c.movesThrough t = .ok xs) :
    if t.before c.base.proposal.move.effective then xs = [] else
    ∃ tail, xs = NextTransfer.mk c.base.proposal none :: tail := by
  simp only [Series.movesThrough,pure,Except.pure,ok_bind,err_bind] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  obtain ⟨⟨children,rows,seen⟩,_,h⟩ := (bind_ok ..).mp ok
  split at h
  · cases h; simp_all
  rename_i late
  rw [if_neg late]
  obtain ⟨rs,_,a⟩ := (bind_ok ..).mp h
  obtain ⟨out,run,e⟩ := (bind_ok ..).mp a
  split at e
  · contradiction
  cases e
  apply list children ⟨c.base.proposal,none⟩ (rs.map Entry.event) out
  rw [← run]
  simp only [ForIn.forIn,List.forIn,Std.Range.forIn,root,child,pure,Except.pure,throw,MonadExceptOf.throw]
  congr 1
  funext p xs
  simp only [root,Std.Range.forIn,pure,Except.pure]
  congr 2
  funext i s
  simp only [child,pure,Except.pure,throw,MonadExceptOf.throw]
  cases children.filter (fun x => x.1 == s.fst.proposal.id) with
  | nil => rfl
  | cons x tail => cases x; cases tail <;> rfl

end Obligations.Audit.MoveHead
