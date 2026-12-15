import Audit.BookCascadeFraction
namespace Obligations.Audit.BookCascade
open BookRefund BookImpute
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Step where
  wire : Wire
  groups : Groups

def reduceBy (b x : Amounts) : Amounts := fun i => b i - x i
def wires (ss : List Step) := ss.map Step.wire
def allocate (s : Step) (b : Amounts) := share b s.groups s.wire.units
def next (s : Step) (b : Amounts) := reduceBy b (allocate s b)

def wellFormed (ss : List Step) := ∀ s ∈ ss, distinct (keys s.groups)

def follows (x : Step → Amounts) : List Step → Amounts → Prop
  | [],_ => True
  | s::ss,b => lawful b s.groups s.wire.units (x s) ∧ follows x ss (reduceBy b (x s))

def result : List Step → Amounts → Except (String × Fraction) Amounts
  | [],b => .ok b
  | s::ss,b =>
    match issue b s.groups s.wire.units with
    | some f => .error (s.wire.id,f)
    | none => result ss (next s b)

def endAt (x : Step → Amounts) : List Step → Amounts → Amounts
  | [],b => b
  | s::ss,b => endAt x ss (reduceBy b (x s))

variable (ss : List Step) (b : Amounts)
theorem computed (h : wellFormed ss) (x : Step → Amounts) (ok : follows x ss b) :
    result ss b = .ok (endAt x ss b) := by
  induction ss generalizing b with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨clear,eq⟩ := (allocation _ _ _ _ (h s (.head _))).mp ok.1
    rw [result,(clean ..).mpr clear,endAt,eq]
    have tail := ok.2
    rw [eq] at tail
    exact ih _ (fun t m => h t (.tail _ m)) tail

theorem unique (h : wellFormed ss) (x y : Step → Amounts)
    (a : follows x ss b) (d : follows y ss b) : ∀ s ∈ ss, x s = y s := by
  induction ss generalizing b with
  | nil => intro s m; cases m
  | cons s ss ih =>
    have ok := h s (.head _)
    have eq := ((allocation _ _ _ _ ok).mp a.1).2.trans ((allocation _ _ _ _ ok).mp d.1).2.symm
    intro t m
    cases m with
    | head => exact eq
    | tail _ mem =>
      have g := a.2
      rw [eq] at g
      exact ih _ (fun j k => h j (.tail _ k)) g d.2 t mem

theorem first_fault (h : wellFormed ss) (id : String) (f : Fraction)
    (bad : result ss b = .error (id,f)) :
    ∃ pre s post prior, ss = pre ++ s :: post ∧ s.wire.id = id ∧
      result pre b = .ok prior ∧ issue prior s.groups s.wire.units = some f ∧
      f.id ∈ keys s.groups ∧ 0 < f.denominator ∧ ¬ f.denominator ∣ f.numerator ∧
      ¬ ∃ x, lawful prior s.groups s.wire.units x := by
  induction ss generalizing b with
  | nil => contradiction
  | cons s ss ih =>
    rw [result] at bad
    split at bad
    · rename_i g e
      cases bad
      obtain ⟨m,pos,no⟩ := fault _ _ _ _ e
      exact ⟨[],s,ss,b,rfl,rfl,rfl,e,m,pos,no,(impossible _ _ _ (h s (.head _))).mp
        (by simp [e])⟩
    rename_i e
    obtain ⟨pre,t,post,q,eq,a,r,rest⟩ := ih _ (fun j k => h j (.tail _ k)) bad
    exact ⟨s::pre,t,post,q,by rw [eq]; rfl,a,by rw [result,e]; exact r,rest⟩

end Obligations.Audit.BookCascade
