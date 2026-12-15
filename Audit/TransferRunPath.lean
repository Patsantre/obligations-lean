import Audit.TransferRun

namespace Obligations.Audit.TransferRun
open ClaimTransfer Priority TransferPriority TransferDelta
open Surety (Moment)
variable {P : Type} [DecidableEq P]

inductive Issue where
  | chronology
  | prejudged
  | origin
  | original (why : ClaimTransfer.Issue)
  | absent
  | account (why : Problem)
  | noHolder
  | changed
  | discrepancy
  | order
  | ending
  deriving DecidableEq

structure Gap where
  time : Moment
  id : Option String
  reason : Issue
  deriving DecidableEq

def explain (c : Contest P) (t seen : Moment) : Issue :=
  match TransferAsOf.position c t seen with
  | .error e => .account e
  | .ok none => .noHolder
  | .ok (some _) => .changed

def step (c : Contest P) (seen : Moment) (g : Title P)
    (prev : Moment) (a : Balance) (w : Wire P) : Except Gap (Line P) :=
  if !prev.before w.time then .error ⟨w.time,some w.id,.order⟩ else
  match point c seen g w.time with
  | none => .error ⟨w.time,some w.id,explain c w.time seen⟩
  | some b => if reconciled g a (line a b w) then .ok (line a b w)
              else .error ⟨w.time,some w.id,.discrepancy⟩

def valid (c : Contest P) (seen : Moment) (g : Title P)
    (prev : Moment) (a : Balance) (w : Wire P) (l : Line P) :=
  prev.before w.time = true ∧ l.wire = w ∧ observed c seen g w.time l.after ∧ reconciled g a l

theorem step_iff (c : Contest P) (seen : Moment) (g : Title P)
    (prev : Moment) (a : Balance) (w : Wire P) (l : Line P) :
    step c seen g prev a w = .ok l ↔ valid c seen g prev a w l := by
  constructor
  · intro h
    unfold step at h
    split at h
    · contradiction
    rename_i chronological
    split at h
    · contradiction
    rename_i b e
    split at h
    · rename_i ok
      cases h
      exact ⟨by simpa using chronological,rfl,(point_iff ..).mp e,ok⟩
    contradiction
  rintro ⟨t,rfl,e,ok⟩
  simp [step,t,(point_iff ..).mpr e,determined g a l ok,ok]

def walk (c : Contest P) (seen : Moment) (g : Title P) :
    Moment → Balance → List (Wire P) → Except Gap (List (Line P))
  | _,_,[] => .ok []
  | prev,a,w::ws =>
    match step c seen g prev a w with
    | .error e => .error e
    | .ok l =>
      match walk c seen g w.time l.after ws with
      | .error e => .error e
      | .ok ls => .ok (l::ls)

def path (c : Contest P) (seen : Moment) (g : Title P) :
    Moment → Balance → List (Wire P) → List (Line P) → Prop
  | _,_,[],[] => True
  | prev,a,w::ws,l::ls => valid c seen g prev a w l ∧ path c seen g w.time l.after ws ls
  | _,_,_,_ => False

theorem walk_iff (c : Contest P) (seen : Moment) (g : Title P)
    (prev : Moment) (a : Balance) (ws : List (Wire P)) (ls : List (Line P)) :
    walk c seen g prev a ws = .ok ls ↔ path c seen g prev a ws ls := by
  induction ws generalizing prev a ls with
  | nil => cases ls <;> simp [walk,path]
  | cons w ws ih =>
    rw [walk]
    cases e : step c seen g prev a w with
    | error err => cases ls <;> simp [path,← step_iff,e]
    | ok l =>
      cases ls with
      | nil => cases h : walk c seen g w.time l.after ws <;> simp [h,path]
      | cons x xs =>
        rw [path,← step_iff,e,Except.ok.injEq]
        by_cases f : l = x
        · subst x
          rw [← ih]
          cases h : walk c seen g w.time l.after ws <;> simp [h]
        cases h : walk c seen g w.time l.after ws <;> simp [h,f]

def finish : Balance → List (Line P) → Balance
  | a,[] => a
  | _,l::ls => finish l.after ls

def total (f : Line P → Nat) : List (Line P) → Nat
  | [] => 0
  | l::ls => f l + total f ls

theorem accounts (c : Contest P) (seen : Moment) (g : Title P)
    (prev : Moment) (a : Balance) (ws : List (Wire P)) (ls : List (Line P))
    (ok : path c seen g prev a ws ls) :
    ls.map Line.wire = ws ∧ (finish a ls).identity = a.identity ∧
    (finish a ls).due + total Line.applied ls = a.due ∧
    a.discharged + total Line.applied ls = (finish a ls).discharged ∧
    total Line.applied ls + total Line.unapplied ls = total (fun l => (cash l.wire).quantity) ls := by
  induction ws generalizing prev a ls with
  | nil => cases ls <;> simp_all [path,total,finish]
  | cons w ws ih =>
    cases ls with
    | nil => contradiction
    | cons l ls =>
      obtain ⟨⟨_,wire,_,identity,applied,used,gross,_⟩,rest⟩ := ok
      obtain ⟨m,i,d,u,q⟩ := ih _ _ _ rest
      simp only [List.map,finish,total]
      exact ⟨by rw [wire,m],i.trans identity.symm,by omega,by omega,by omega⟩

end Obligations.Audit.TransferRun
