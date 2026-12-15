import Audit.BatchCounterCreditJoint

namespace Obligations.Audit.CreditOperations
open Discharge LedgerRow LedgerPacts
open Surety (Moment)
open Subsidiary (Portion)
variable {P : Type} [DecidableEq P]
abbrev Row (P : Type) := Discharge.Record String P

def coherent (rs : List (Row P)) :=
  ∀ x ∈ rs, ∀ y ∈ rs, x.id = y.id → x = y

variable (b : Book String P) (k : Target String P) (t : Moment) (d : Duty String P)

theorem noClash (rows todo : List (Row P)) (s : HistoryFrom d.case t)
    (all) (out) (run : d.readRows b k t rows rows.eraseDups todo s all = .ok out) :
    ∀ x ∈ todo, ∀ y ∈ rows, x.id = y.id → x = y := by
  induction todo generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [Duty.readRows] at run
    obtain ⟨step,h,rest⟩ := (LedgerInsert.seq ..).mp run
    intro z m y hy eq
    rcases List.mem_cons.mp m with rfl|prior
    · by_cases diff : z = y
      · exact diff
      have clash : rows.any (fun w => w.id == z.id && z != w) = true :=
        List.any_eq_true.mpr ⟨y,hy,by simp [eq,diff]⟩
      simp only [Duty.readRow,clash,if_true,fail] at h
    exact ih _ _ rest z prior y hy eq

def directRows :=
  b.records.filter fun x => x.target == k && x.when == t && perf x &&
    Delay.together [x.ground.applies k t,x.happened.atTime t] == some true

theorem member (x : Row P) :
    x ∈ directRows b k t ↔ x ∈ b.records ∧ x.target = k ∧ x.when = t ∧ perf x = true ∧
      Delay.together [x.ground.applies k t,x.happened.atTime t] = some true := by
  simp [directRows,List.mem_filter,and_assoc]

theorem consistent (c : Delay.Case String P)
    (found : b.findDuty k = .ok d) (read : b.history k t t = .ok c) :
    coherent (directRows b k t) := by
  have clock : t.before t = false := by simp [Moment.before]
  let rows := b.records.filter (fun x => x.target == k && !t.before x.when)
  have incl (x) (m : x ∈ directRows b k t) : x ∈ rows := by
    obtain ⟨mem,key,time,_⟩ := (member ..).mp m
    exact List.mem_filter.mpr ⟨mem,by simp [key,time,clock]⟩
  simp only [Book.history,found,okStep,Duty.readHistory,Duty.readRecordedHistory,ForIn.forIn,
    List.forIn,clock,Bool.false_eq_true,if_false,fail,pureStep] at read
  cases g : d.case.schedule.completeThrough.before t <;>
    simp only [g,if_true,Bool.false_eq_true,if_false,fail,pureStep] at read
  all_goals first | contradiction | skip
  generalize eq : Duty.readRows d b k t _ _ _ _ _ = v at read
  cases v with
  | error => contradiction
  | ok r =>
    intro x m y n same
    exact noClash b k t d rows _ _ _ _ eq x ((PublicActRegister.erase_members ..).mpr (incl x m))
      y (incl y n) same

def distinct : List (Row P) → List (Row P)
  | [] => []
  | x::xs => x :: (distinct xs).filter (·.id != x.id)

def separate : List (Row P) → Prop
  | [] => True
  | x::xs => (∀ y ∈ xs, y.id ≠ x.id) ∧ separate xs

theorem filtered (rs : List (Row P)) (f : Row P → Bool) (ok : separate rs) :
    separate (rs.filter f) := by
  induction rs with
  | nil => trivial
  | cons x xs ih =>
    rw [separate] at ok
    cases h : f x <;> simp only [List.filter,h]
    · exact ih ok.2
    exact ⟨fun y m => ok.1 y (List.mem_filter.mp m).1,ih ok.2⟩

theorem once (rs : List (Row P)) : separate (distinct rs) := by
  induction rs with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨fun y m => by simpa using (List.mem_filter.mp m).2,filtered _ _ ih⟩

theorem retains (rs : List (Row P)) (ok : coherent rs) (x : Row P) :
    x ∈ distinct rs ↔ x ∈ rs := by
  induction rs with
  | nil => rfl
  | cons y ys ih =>
    have tail : coherent ys := fun u m v n => ok u (.tail _ m) v (.tail _ n)
    simp only [distinct,List.mem_cons,List.mem_filter,bne_iff_ne,ih tail]
    constructor
    · rintro (eq|⟨m,_⟩)
      · exact .inl eq
      exact .inr m
    rintro (eq|m)
    · exact .inl eq
    by_cases h : x.id = y.id
    · exact .inl (ok x (.tail _ m) y (.head _) h)
    exact .inr ⟨m,h⟩

end Obligations.Audit.CreditOperations
