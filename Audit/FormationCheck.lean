import Obligations.Formation
import Audit.CreditMoneyLifeReview

namespace Obligations.Audit.FormationCheck
open Formation CreditMoneyCatalog CreditMoneyScan CreditMoneyLife
open Surety
variable {P : Type} [DecidableEq P]
abbrev Sources (P : Type) := List (Origin P)

def only (os : Sources P) (k : Key P) (o : Origin P) :=
  o ∈ os ∧ o.target = k ∧ ∀ z ∈ os, z.target = k → z = o

inductive Issue where
  | missing | competing | prematureEvidence | unknown | rejected | beforeOpening | earlierGap | principal
  | unreadable (reason : Reason)

def lookup (os : Sources P) (k : Key P) : Except Issue (Origin P) :=
  match os.filter (fun o => decide (o.target = k)) with
  | [] => .error .missing
  | h::t => if t.all (fun o => decide (o = h)) then .ok h else .error .competing

theorem lookup_iff (os : Sources P) (k : Key P) (o : Origin P) :
    lookup os k = .ok o ↔ only os k o := by
  let xs := os.filter (fun z => decide (z.target = k))
  have mem (z) : z ∈ xs ↔ z ∈ os ∧ z.target = k := by simp [xs,List.mem_filter]
  have eq : only os k o ↔ o ∈ xs ∧ ∀ z ∈ xs, z = o := by
    simp only [only,mem,and_imp,and_assoc]
  rw [eq]
  unfold lookup
  change (match xs with
    | [] => Except.error Issue.missing
    | h::t => if t.all (fun z => decide (z = h)) then .ok h else .error .competing) = _ ↔ _
  cases xs with
  | nil => simp
  | cons h t =>
    constructor
    · simp only
      split
      · rename_i all
        intro e
        cases e
        exact ⟨.head _,fun z m => (List.mem_cons.mp m).elim id
          (fun p => of_decide_eq_true (List.all_eq_true.mp all z p))⟩
      intro e; contradiction
    rintro ⟨_,all⟩
    have same := all h (.head _)
    subst h
    have test : t.all (fun z => decide (z = o)) = true :=
      List.all_eq_true.mpr (fun z m => decide_eq_true (all z (.tail _ m)))
    simp [test]

def priorOk (prev : Option Moment) (o : Origin P) :=
  prev.elim true (fun t => t.before o.arose)

def dated (o : Origin P) :=
  match o.happened with
  | .decided true t => !t.before o.occurred
  | _ => true

def anchored (o : Origin P) (prev : Option Moment) (x : Slice P) {k : Key P} (e : Entry x k) :=
  established o x.time x.time ∧ (opens (single x k e)).before o.arose = false ∧
  dated o = true ∧ priorOk prev o = true ∧ o.principal = e.val.history.schedule.units

def test (o : Origin P) (prev : Option Moment) (x : Slice P) {k : Key P} (e : Entry x k) :
    Option Issue :=
  match Formation.assess o x.time x.time with
  | none => some .unknown
  | some false => some .rejected
  | some true =>
    if (opens (single x k e)).before o.arose then some .beforeOpening
    else if !dated o then some .prematureEvidence
    else if !priorOk prev o then some .earlierGap
    else if o.principal != e.val.history.schedule.units then some .principal else none

theorem test_iff (o : Origin P) (prev : Option Moment) (x : Slice P) {k : Key P} (e : Entry x k) :
    test o prev x e = none ↔ anchored o prev x e := by
  rw [anchored,← Formation.exact]
  cases h : Formation.assess o x.time x.time with
  | none => simp [test,h]
  | some b =>
    cases b
    · simp [test,h]
    cases d : dated o <;> cases a : (opens (single x k e)).before o.arose <;> cases p : priorOk prev o <;>
      simp [test,h,a,p,d]

end Obligations.Audit.FormationCheck
