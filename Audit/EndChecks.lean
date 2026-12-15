import Audit.ConfirmedCoverage

namespace Obligations.Audit.EndChecks
open Delay
open Surety (Moment)
open Subsidiary (Portion)
variable {P : Type} [DecidableEq P]
variable (c : Case String P) (t : Moment)

def conflict (e : EndOfPerformance String P) :=
  c.ends.any (fun y => y.ref == e.ref && y.id == e.id && Side.atEvent.reached t y.when && y != e)

def Valid (e : EndOfPerformance String P) :=
  e.part.lo ≤ e.part.hi ∧ e.part.hi ≤ c.schedule.units ∧ conflict c t e = false

def Checks := ∀ e ∈ c.ends, e.ref = c.schedule.ref → Side.atEvent.reached t e.when = true → Valid c t e

def Certain := ∀ e ∈ c.ends, e.ref = c.schedule.ref → Side.atEvent.reached t e.when = true →
  e.established.atTime t = some true

private theorem tested (todo yes maybe : List (EndOfPerformance String P))
    (all : ∀ e ∈ c.ends, c.confirmedAt t t .atEvent e → e ∈ todo ∨ e ∈ yes)
    (out) (ok : c.classifyEnds t t .atEvent todo yes maybe all = .ok out)
    (x : EndOfPerformance String P) (m : x ∈ todo)
    (ref : x.ref = c.schedule.ref) (when : Side.atEvent.reached t x.when = true) : Valid c t x := by
  induction todo generalizing yes maybe with
  | nil => contradiction
  | cons e tail ih =>
    rw [Case.classifyEnds] at ok
    by_cases active : (e.ref != c.schedule.ref || !Side.atEvent.reached t e.when) = true
    · simp only [dif_pos active,bind,Except.bind,pure,Except.pure] at ok
      split at ok
      · contradiction
      · rename_i v h
        rcases List.mem_cons.mp m with rfl | old
        · simp [ref,when] at active
        cases ok
        exact ih _ _ _ h old
    simp only [dif_neg active,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · contradiction
    rename_i sizes
    split at ok
    · contradiction
    rename_i fresh
    rcases List.mem_cons.mp m with rfl | old
    · simp at sizes
      exact ⟨sizes.1,sizes.2,Bool.eq_false_iff.mpr fresh⟩
    split at ok <;> exact ih _ _ _ ok old

theorem checks (p : Portion) (v : Position) (ok : c.position p t t = .ok v) : Checks c t := by
  cases h : c.classifyEnds t t .atEvent c.ends [] [] (fun _ m _ => .inl m) with
  | ok lists => exact fun x m => tested c t _ _ _ _ lists h x m
  | error err =>
    simp only [Case.position,Case.boundedPosition,Case.accountedPosition,bind,Except.bind,
      pure,Except.pure,Except.map,h] at ok
    cases a : t.before t <;> cases b : c.schedule.completeThrough.before t <;>
      cases d : decide (p.hi < p.lo) || decide (p.hi > c.schedule.units) <;>
      simp only [a,b,d,if_true,if_false,Bool.false_eq_true] at ok <;> contradiction

theorem classified (good : Checks c t) (certain : Certain c t)
    (todo yes : List (EndOfPerformance String P))
    (all : ∀ e ∈ c.ends, c.confirmedAt t t .atEvent e → e ∈ todo ∨ e ∈ yes)
    (sub : ∀ e ∈ todo, e ∈ c.ends) :
    ∃ out, c.classifyEnds t t .atEvent todo yes [] all = .ok out ∧ out.val.2 = [] := by
  induction todo generalizing yes with
  | nil => exact ⟨_,rfl,rfl⟩
  | cons e tail ih =>
    rw [Case.classifyEnds]
    have m := sub e (.head _)
    have rest : ∀ x ∈ tail, x ∈ c.ends := fun x h => sub x (.tail _ h)
    by_cases active : (e.ref != c.schedule.ref || !Side.atEvent.reached t e.when) = true
    · simp only [dif_pos active,bind,Except.bind,pure,Except.pure]
      have skip : ¬c.confirmedAt t t .atEvent e := by
        intro hit
        simp [hit.1,hit.2.1] at active
      have next : ∀ x ∈ c.ends, c.confirmedAt t t .atEvent x → x ∈ tail ∨ x ∈ yes := by
        intro x mem h
        rcases all x mem h with l | r
        · rcases List.mem_cons.mp l with rfl | old
          · contradiction
          exact .inl old
        exact .inr r
      obtain ⟨out,h,empty⟩ := ih yes next rest
      rw [h]
      exact ⟨_,rfl,empty⟩
    simp only [dif_neg active,bind,Except.bind,pure,Except.pure]
    simp at active
    obtain ⟨lo,hi,none⟩ := good e m active.1 active.2
    have known := certain e m active.1 active.2
    unfold conflict at none
    simp only [decide_eq_false (Nat.not_lt_of_le lo),decide_eq_false (Nat.not_lt_of_le hi),
      Bool.or_self,none,Bool.false_eq_true,if_false]
    split
    · exact ih _ _ rest
    all_goals rename_i bad; rw [known] at bad; contradiction

theorem available (good : Checks c t) (certain : Certain c t)
    (plain : c.interruptions = [] ∧ c.barriers = [] ∧ c.schedule.paid = []) (complete : c.schedule.completeThrough = t)
    (p : Portion) (lo : p.lo ≤ p.hi) (hi : p.hi ≤ c.schedule.units) :
    ∃ v, c.position p t t = .ok v := by
  obtain ⟨⟨ref,opens,units,due,paid,stamp⟩,bars,ends,windows⟩ := c
  obtain ⟨rfl,rfl,rfl⟩ := plain
  let a : Case String P := ⟨⟨ref,opens,units,due,[],stamp⟩,[],ends,[]⟩
  obtain ⟨lists,h,empty⟩ := classified a t good certain _ [] (fun _ m _ => .inl m) (fun _ m => m)
  have no : a.interruptions = [] := rfl
  have none : a.barriers = [] := rfl
  have clock : t.before t = false := by simp [Moment.before]
  change a.schedule.completeThrough = t at complete
  change p.hi ≤ a.schedule.units at hi
  change ∃ v, a.position p t t = .ok v
  have completeAt : a.schedule.completeThrough.before t = false := by rw [complete]; exact clock
  have nilEmpty : ([] : List (Interruption String)).isEmpty = true := rfl
  cases act : a.accountedPosition p t t with
  | ok v =>
    simp [Case.position,Case.boundedPosition,act,Except.map]
  | error err =>
    simp [Case.accountedPosition,h,empty,no,none,clock,completeAt,nilEmpty,List.isEmpty,Nat.not_lt_of_le hi,
      Nat.not_lt_of_le lo,bind,Except.bind,pure,Except.pure,Except.map] at act
    split at act
    · split at act
      · contradiction
      · rename_i bad
        exact False.elim (bad rfl)
    contradiction

end Obligations.Audit.EndChecks
