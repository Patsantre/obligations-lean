import Obligations.Setoff

namespace Obligations.Audit.PostingPlan
open Setoff Discharge
open Surety (Moment)
variable {P : Type} [DecidableEq P]
variable (b : Book String P) (n : Notice P) (holder : P) (cut : Moment)

theorem one (arrival : n.delivered = some cut) :
    collectStages b [n] (fun _ => holder) cut = n.stages (sourceBook b [n.id]) cut holder := by
  have ids : [n].eraseDups = [n] := rfl
  have self : cut.before cut = false := by simp [Moment.before]
  unfold collectStages
  rw [ids]
  simp [List.find?,List.filter,List.any,arrival,self,Option.any,bind,Except.bind,pure,Except.pure,
    forIn,List.forIn,List.forIn.loop]
  cases h : n.stages (sourceBook b [n.id]) cut holder <;> simp [h]

def plan (l : Result P) :=
  ∃ raw, n.stages (sourceBook b [n.id]) cut holder = .ok raw ∧
    ReplayedInOrder b [n] cut (byDecision raw) l

theorem posted (arrival : n.delivered = some cut) (l : Result P) :
    postAssigned b n holder cut = .ok l ↔ plan b n holder cut l := by
  rw [postAssigned_iff_steps,one b n holder cut arrival]
  rfl

end Obligations.Audit.PostingPlan
