import Audit.BookRefineFactor
namespace Obligations.Audit.BookRefine
open BookCascade BookImpute
open BookRefund (numbers)
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem advance (s : Step) (b : Amounts) (ok : distinct (keys s.groups))
    (e : issue b s.groups s.wire.units = none) (k : Nat) (ts : List Step) :
    result (magnify k s :: ts) (times k b) = result ts (times k (next s b)) := by
  have h : lawful b s.groups s.wire.units (allocate s b) :=
    (allocation _ _ _ _ ok).mpr ⟨(clean ..).mp e,rfl⟩
  obtain ⟨a,f⟩ := (allocation _ _ _ _ ok).mp (preserve k _ _ _ _ h)
  have z : next (magnify k s) (times k b) = times k (next s b) := by
    change reduceBy (times k b) (share (times k b) s.groups (k*s.wire.units)) = _
    rw [← f]
    funext i
    exact (Nat.mul_sub_left_distrib ..).symm
  have clear : issue (times k b) (magnify k s).groups (magnify k s).wire.units = none :=
    (clean ..).mpr a
  rw [result,clear,z]

def refineFor : Nat → List Step → Amounts → Nat
  | 0,_,_ => 1
  | _+1,[],_ => 1
  | n+1,s::ss,b =>
    let k := unitFor s b
    refineFor n (enlarge k ss) (next (magnify k s) (times k b)) * k

def factor (ss : List Step) (b : Amounts) := refineFor ss.length ss b

theorem complete (n : Nat) (ss : List Step) (b : Amounts)
    (h : wellFormed ss) (len : ss.length = n) :
    0 < refineFor n ss b ∧ ∃ out, runAt (refineFor n ss b) ss b = .ok out := by
  induction n generalizing ss b with
  | zero =>
    cases ss with
    | nil => exact ⟨Nat.zero_lt_succ 0,_,rfl⟩
    | cons => contradiction
  | succ n ih =>
    cases ss with
    | nil => contradiction
    | cons s ss =>
      let k := unitFor s b
      let u := next (magnify k s) (times k b)
      let l := refineFor n (enlarge k ss) u
      obtain ⟨pos,out,e⟩ := ih (enlarge k ss) u (valid _ _ (fun t m => h t (.tail _ m)))
        (by simpa [enlarge] using len)
      refine ⟨Nat.mul_pos pos (oneStep s b).1,out,?_⟩
      change result (enlarge (l*k) (s::ss)) (times (l*k) b) = _
      rw [← twice,← compose]
      exact (advance (magnify k s) _ (h s (.head _)) (oneStep s b).2 l
        (enlarge l (enlarge k ss))).trans e

theorem finite (ss : List Step) (b : Amounts) (h : wellFormed ss) :
    0 < factor ss b ∧ ∃ out, runAt (factor ss b) ss b = .ok out :=
  complete _ _ _ h rfl

end Obligations.Audit.BookRefine
