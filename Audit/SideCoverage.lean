import Audit.PortionPartitionConsistency
import Obligations.Discharge

namespace Obligations.Audit.SideCoverage
open Delay PortionPartitionConsistency
open Surety (Moment)
open Subsidiary (Portion)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (side : Side) (c : Case K P) (cut seen : Moment)

private theorem classify (todo yes maybe : List (EndOfPerformance K P))
    (all : ∀ e ∈ c.ends, c.confirmedAt cut seen side e → e ∈ todo ∨ e ∈ yes)
    (out) (ok : c.classifyEnds cut seen side todo yes maybe all = .ok out)
    (x : EndOfPerformance K P) (m : x ∈ out.val.1) :
    x ∈ yes ∨ (x ∈ todo ∧ c.confirmedAt cut seen side x) := by
  induction todo generalizing yes maybe with
  | nil =>
    rw [Case.classifyEnds] at ok
    cases ok
    exact .inl m
  | cons e tail ih =>
    have skip (rest : List (EndOfPerformance K P)) (prf)
        (next : c.classifyEnds cut seen side tail yes rest prf = .ok out) :
        x ∈ yes ∨ x ∈ e :: tail ∧ c.confirmedAt cut seen side x := by
      rcases ih yes rest prf next with mem | ⟨mem,fact⟩
      · exact .inl mem
      · exact .inr ⟨List.mem_cons_of_mem _ mem,fact⟩
    rw [Case.classifyEnds] at ok
    by_cases active : (e.ref != c.schedule.ref || !side.reached cut e.when) = true
    · simp only [dif_pos active,bind,Except.bind,pure,Except.pure] at ok
      split at ok
      · contradiction
      · rename_i v h
        cases ok
        exact skip _ _ h
    · simp only [dif_neg active,bind,Except.bind,pure,Except.pure] at ok
      by_cases bad : (decide (e.part.hi < e.part.lo) || decide (e.part.hi > c.schedule.units)) = true
      · simp [bad] at ok
      rw [if_neg bad] at ok
      by_cases clash : (c.ends.any fun y => y.ref == e.ref && y.id == e.id &&
          side.reached cut y.when && y != e) = true
      · rw [if_pos clash] at ok; contradiction
      rw [if_neg clash] at ok
      split at ok
      · rename_i known
        rcases ih (e :: yes) maybe _ ok with mem | ⟨mem,fact⟩
        · rcases List.mem_cons.mp mem with rfl | old
          · simp at active
            exact .inr ⟨.head _,active.1,active.2,known⟩
          · exact .inl old
        · exact .inr ⟨List.mem_cons_of_mem _ mem,fact⟩
      · exact skip _ _ ok
      · exact skip _ _ ok

def closed :=
  (c.ends.filter fun e => e.ref == c.schedule.ref && side.reached cut e.when &&
      e.established.atTime seen == some true).map (·.part)

theorem member (q : Portion) :
    q ∈ closed side c cut seen ↔ ∃ e ∈ c.ends, c.confirmedAt cut seen side e ∧ e.part = q := by
  simp [closed,List.mem_map,List.mem_filter,Case.confirmedAt,and_assoc]

theorem same (out) (ok : c.classifyEnds cut seen side c.ends [] []
    (fun _ m _ => .inl m) = .ok out) (p : Portion) :
    p.covered (out.val.1.map (·.part)) = p.covered (closed side c cut seen) := by
  apply covered_ext
  intro u _ _
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨q,m,has⟩
    obtain ⟨e,inside,rfl⟩ := List.mem_map.mp m
    obtain bad | ⟨mem,fact⟩ := classify side c cut seen _ _ _ _ out ok e inside
    · cases bad
    exact ⟨e.part,(member side ..).mpr ⟨e,mem,fact,rfl⟩,has⟩
  · rintro ⟨q,m,has⟩
    obtain ⟨e,inside,fact,rfl⟩ := (member side ..).mp m
    exact ⟨e.part,List.mem_map.mpr ⟨e,out.property e inside fact,rfl⟩,has⟩

private theorem prefix_zero (p : Portion) (xs : List Portion) :
    p.covered (⟨0,0⟩ :: xs) = p.covered xs := by
  apply covered_ext
  intro u _ _
  simp [List.any,Portion.has,Nat.not_lt_zero]

def Plain := c.interruptions = [] ∧ c.barriers = [] ∧ c.schedule.paid = [] ∧
  side.reached cut c.schedule.opens = true

theorem amount (plain : Plain side c cut) (p : Portion) (v : Position)
    (clock : seen.before cut = false) (completeAt : c.schedule.completeThrough.before cut = false)
    (lo : p.lo ≤ p.hi) (hi : p.hi ≤ c.schedule.units)
    (ok : c.position p cut seen side = .ok v) :
    v.outstanding = p.hi - p.lo - p.covered (closed side c cut seen) := by
  obtain ⟨⟨ref,opens,units,due,paid,complete⟩,barriers,ends,windows⟩ := c
  obtain ⟨rfl,rfl,rfl,started⟩ := plain
  let a : Case K P := ⟨⟨ref,opens,units,due,[],complete⟩,[],ends,[]⟩
  cases classified : a.classifyEnds cut seen side a.ends [] [] (fun _ m _ => .inl m) with
  | error err =>
    change a.position p cut seen side = .ok v at ok
    change a.schedule.completeThrough.before cut = false at completeAt
    change p.hi ≤ a.schedule.units at hi
    simp [Case.position,Case.boundedPosition,Case.accountedPosition,classified,Except.map,pure,Except.pure,bind,Except.bind,clock,completeAt,Nat.not_lt_of_le hi,Nat.not_lt_of_le lo] at ok
  | ok lists =>
    have eq := same side a cut seen lists classified p
    have nilEmpty : ([] : List (Interruption K)).isEmpty = true := rfl
    cases act : a.accountedPosition p cut seen side with
    | error err =>
      change a.position p cut seen side = .ok v at ok
      simp [Case.position,Case.boundedPosition,act,Except.map] at ok
    | ok value =>
      change a.position p cut seen side = .ok v at ok
      simp [Case.position,Case.boundedPosition,act,Except.map] at ok
      subst v
      have no : a.interruptions = [] := rfl
      have bars : a.barriers = [] := rfl
      change a.schedule.completeThrough.before cut = false at completeAt
      change p.hi ≤ a.schedule.units at hi
      simp [Case.accountedPosition,nilEmpty,classified,no,bars,
        clock,completeAt,Nat.not_lt_of_le hi,Nat.not_lt_of_le lo,bind,Except.bind,pure,Except.pure,Except.map] at act
      let s := (a.schedule.portions side cut).1
      let range : Portion := ⟨max p.lo s.lo,min p.hi s.hi⟩
      have whole : range = p := by
        change side.reached cut opens = true at started
        change p.hi ≤ units at hi
        have stock : s = ⟨0,units⟩ := by
          simp [s,a,Schedule.portions,started]
          change min units 0 = 0 ∧ max (min units 0) units = units
          simp
        simp [range,stock,Nat.min_eq_left hi]
      have finish (xs : List Portion) (h : p.covered xs = p.covered (closed side a cut seen))
          (e : range.hi - range.lo - range.covered xs = value.val.outstanding) :
          value.val.outstanding = p.hi - p.lo - p.covered (closed side a cut seen) := by
        rw [whole,h] at e
        exact e.symm
      by_cases nonempty : lists.val.1.isEmpty = false ∨ lists.val.2.isEmpty = false
      · rw [if_pos nonempty] at act
        split at act
        ·
          apply finish (⟨0,0⟩ :: lists.val.1.map (·.part)) ((prefix_zero ..).trans eq)
          cases act
          rfl
        · cases h : lists.val.2 <;> simp [h] at act
      · rw [if_neg nonempty] at act
        apply finish _ eq
        cases act
        rfl

end Obligations.Audit.SideCoverage
