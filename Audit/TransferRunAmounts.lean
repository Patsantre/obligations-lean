import Audit.TransferRunBook

namespace Obligations.Audit.TransferRun
open ClaimTransfer Priority TransferPriority TransferDelta TransferReplay
open Surety (Moment)
variable {P : Type} [DecidableEq P]

def gross : List (Wire P) → Nat
  | [] => 0
  | w::ws => (cash w).quantity + gross ws

theorem gross_lines (ls : List (Line P)) :
    total (fun l => (cash l.wire).quantity) ls = gross (ls.map Line.wire) := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [total,List.map,gross,ih]

theorem directTotal (c : Contest P) (seen : Moment) (g : Title P)
    (prev : Moment) (a : Balance) (ws : List (Wire P)) (ls : List (Line P))
    (ok : path c seen g prev a ws ls) (all : ∀ w ∈ ws, direct g w = true) :
    (finish a ls).due = a.due - gross ws ∧ total Line.applied ls = min a.due (gross ws) ∧
    total Line.unapplied ls = gross ws - a.due ∧
    (finish a ls).received = a.received + total Line.applied ls := by
  have pair : (finish a ls).due = a.due - gross ws ∧
      (finish a ls).received = a.received + total Line.applied ls := by
    induction ws generalizing prev a ls with
    | nil => cases ls <;> simp_all [path,gross,total,finish]
    | cons w ws ih =>
      cases ls with
      | nil => contradiction
      | cons l ls =>
        obtain ⟨⟨_,rfl,_,_,amount,_,_,d⟩,rest⟩ := ok
        obtain ⟨use,received⟩ := d (all _ (.head _))
        obtain ⟨rem,rec⟩ := ih _ _ _ rest (fun v m => all v (.tail _ m))
        simp only [finish,gross,total]
        constructor <;> omega
  obtain ⟨rows,_,due,_,paid⟩ := accounts _ _ _ _ _ _ _ ok
  rw [gross_lines,rows] at paid
  exact ⟨pair.1,by omega,by omega,pair.2⟩

theorem staysClosed (c : Contest P) (seen : Moment) (g : Title P)
    (prev : Moment) (a : Balance) (ws : List (Wire P)) (ls : List (Line P))
    (ok : path c seen g prev a ws ls) (zero : a.due = 0) :
    ∀ l ∈ ls, l.applied = 0 ∧ l.after.due = 0 ∧ l.unapplied = (cash l.wire).quantity := by
  induction ws generalizing prev a ls with
  | nil => cases ls <;> simp_all [path]
  | cons w ws ih =>
    cases ls with
    | nil => contradiction
    | cons l ls =>
      obtain ⟨⟨_,_,_,_,d,_,money,_⟩,rest⟩ := ok
      intro x m
      rcases List.mem_cons.mp m with rfl|e
      · exact ⟨by omega,by omega,by omega⟩
      exact ih _ _ _ rest (by omega) x e

def smaller : List (Line P) → List (Line P) → Prop
  | [],[] => True
  | l::ls,r::rs => l.wire = r.wire ∧ l.applied ≤ r.applied ∧ r.unapplied ≤ l.unapplied ∧
      l.after.due ≤ r.after.due ∧ smaller ls rs
  | _,_ => False

theorem comparePaths (c d : Contest P) (t u : Moment) (g : Title P)
    (prev : Moment) (a b : Balance) (ws : List (Wire P)) (ls rs : List (Line P))
    (left : path c t g prev a ws ls) (right : path d u g prev b ws rs)
    (all : ∀ w ∈ ws, direct g w = true) (order : a.due ≤ b.due) : smaller ls rs := by
  induction ws generalizing prev a b ls rs with
  | nil => cases ls <;> cases rs <;> simp_all [path,smaller]
  | cons w ws ih =>
    cases ls with
    | nil => contradiction
    | cons l ls =>
      cases rs with
      | nil => contradiction
      | cons r rs =>
        obtain ⟨⟨_,lw,_,_,ld,_,lm,dl⟩,tl⟩ := left
        obtain ⟨⟨_,rw,_,_,rd,_,rm,dr⟩,tr⟩ := right
        have first := all w (.head _)
        rw [lw] at lm dl
        rw [rw] at rm dr
        have useL := (dl first).1
        have useR := (dr first).1
        have le : l.after.due ≤ r.after.due := by omega
        exact ⟨lw.trans rw.symm,by omega,by omega,le,
          ih _ _ _ _ _ tl tr (fun x m => all x (.tail _ m)) le⟩

theorem comparison (c d : Contest P) (w : Wire P) (stop t u : Moment)
    (l r : Book P) (left : follows c w stop t l) (right : follows d w stop u r)
    (same : raw c stop = raw d stop) (title : l.title = r.title)
    (all : ∀ x ∈ l.lines, direct l.title x.wire = true) (le : l.start.due ≤ r.start.due) :
    smaller l.lines r.lines ∧ l.last.due ≤ r.last.due ∧
    r.last.due - l.last.due ≤ r.start.due - l.start.due ∧
    r.start.due - l.start.due =
      (r.last.due - l.last.due) + (total Line.unapplied l.lines - total Line.unapplied r.lines) := by
  obtain ⟨_,_,_,ws,e,_,_,p,_⟩ := left
  obtain ⟨_,_,_,vs,f,_,_,q,_⟩ := right
  have eq := Except.ok.inj (e.symm.trans (same.trans f))
  subst vs
  rw [← title] at q
  have yes : ∀ x ∈ suffix w ws, direct l.title x = true := by
    rw [← (accounts _ _ _ _ _ _ _ p).1]
    intro x m
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp m
    exact all y mem
  obtain ⟨a,_,b,_⟩ := directTotal _ _ _ _ _ _ _ p yes
  obtain ⟨i,_,j,_⟩ := directTotal _ _ _ _ _ _ _ q yes
  unfold Book.last
  exact ⟨comparePaths _ _ _ _ _ _ _ _ _ _ _ p q yes le,by omega,by omega,by omega⟩

end Obligations.Audit.TransferRun
