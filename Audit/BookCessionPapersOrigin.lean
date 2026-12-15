import Audit.BookLettersTests
namespace Obligations.Audit.BookCessionPapers
open ClaimTransfer
open Surety (Moment)
open IndependentGuarantee.Presentation (CopyForm)
variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def standard (need : Requirement K) : Requirement K :=
  match need.material with
  | .information _ => {need with acceptedForms := []}
  | .document _ =>
    let forms := [CopyForm.original,.copy,.certifiedCopy].filter need.acceptedForms.contains
    {need with acceptedForms := if forms.length = 3 then [] else forms}

def needs (v : Inventory K P) := (v.requirements.map standard).eraseDups
def duty (s : Stage K P) (n : Requirement K) : Obligation P (SupplyAct K) :=
  ⟨s.proposal.move.fromParty,s.proposal.move.toParty,
    .perform ⟨s.proposal.move.right,s.proposal.id,s.quantity,n.material⟩⟩

def missing (v : Inventory K P) (s : Stage K P) (t : Moment) (n : Requirement K) :=
  !v.handed.any (fun r => r.fulfils s.proposal s.proposal.move.fromParty n t)

theorem balance (v : Inventory K P) (c : Series K P I) (s : Stage K P) (t : Moment)
    (right : v.right = c.base.claim.id) (hit : c.stageFor v.deal t = .ok (some s))
    (passed : s.finding.passes = true) (sale : s.proposal.route = .agreement true true)
    (clear : ((needs v).map Requirement.material).eraseDups.length = (needs v).length) :
    v.outstanding c t = .ok (((needs v).filter (missing v s t)).map (duty s)) := by
  simp [Inventory.outstanding,right,hit,passed,sale,bind,Except.bind,pure,Except.pure]
  rw [if_pos (by exact clear)]
  suffices general : ∀ (xs : List (Requirement K)) (acc : List (Obligation P (SupplyAct K))),
      (forIn xs acc fun n a => if missing v s t n then
          Except.ok (ForInStep.yield (duty s n :: a)) else Except.ok (ForInStep.yield a)) =
        (Except.ok (((xs.filter (missing v s t)).map (duty s)).reverse ++ acc) : Except Issue _) by
    have e := general (needs v) []
    simp [missing,duty] at e
    erw [e]
    simp [missing,duty]
  intro xs
  induction xs with
  | nil => intro acc; rfl
  | cons n xs ih =>
    intro acc
    cases h : missing v s t n <;>
      simp [List.forIn,List.forIn.loop,h,List.filter,bind,Except.bind] at ih ⊢ <;> simp [ih]

end Obligations.Audit.BookCessionPapers
