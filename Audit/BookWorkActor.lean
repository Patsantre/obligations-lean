import Audit.BookWorkRoute
import Audit.PerformerConsistency
import Audit.ResponsibilityConsistency

namespace Obligations.Audit.BookWork
open Consistency Composition PerformanceActors
open ClaimTransfer.Statutory (Evidence)
variable {P : Type} [DecidableEq P]
variable (file : BookElection.File P) (contract : String)

inductive Engagement where
  | employee
  | delegated
  | special (provision : String)
  deriving DecidableEq

structure Incident (file : BookElection.File P) where
  actor : P
  notBuyer : actor ≠ file.buyer
  notSeller : actor ≠ file.seller
  engagement : Engagement
  facts : Responsibility.Facts String

variable (i : Incident file)

def direct := match i.engagement with
  | .special k => some k
  | _ => none

def conduct : Conduct String P :=
  let role := match i.engagement with
    | .employee => Role.employee
    | _ => .thirdParty .creditorKnewOrShouldKnow
  let r := ref file contract
  let yes := evidence file true
  {ref := r,id := "действие",performer := i.actor,when := moment file 2,
   service := {contract := contract,duty := file.work,debtor := file.buyer,performer := i.actor,role := role,starts := moment file 1,established := yes},
   inPerformance := yes,causedBreach := yes,
   directRule := (direct file i).map (fun k => ⟨k,r,i.actor,yes⟩)}

def attribution : Assessment (PerformerConsistency.History String P) Unit :=
  ⟨⟨conduct file contract i,direct file i⟩,moment file 2,moment file 2,()⟩

def result : Attribution String P :=
  let r := ref file contract
  match i.engagement with
  | .employee => ⟨r,.employee⟩
  | .delegated => ⟨r,.entrusted⟩
  | .special k => ⟨{r with debtor := i.actor},.directByLaw k⟩

theorem actor_read :
    Witness (PerformerConsistency.model String P) (attribution file contract i) (result file contract i) ∧
    (conduct file contract i).resolve (moment file 2) (moment file 2) = .ok (some (result file contract i)) := by
  have valid : (PerformerConsistency.model String P).admissible (attribution file contract i) := by
    refine ⟨?_,?_,rfl,?_,i.notBuyer,i.notSeller,rfl,rfl,rfl,rfl,?_,rfl,?_,?_,?_,?_⟩
    all_goals try simp [attribution,conduct,ref,moment,evidence,Evidence.atTime,Surety.Moment.before]
    cases role : i.engagement <;> simp [direct,role,evidence,Evidence.atTime,moment,Surety.Moment.before]
  obtain ⟨actual,w⟩ := PerformerConsistency.actor_realizable _ valid
  have eq := w.1
  rw [eq] at w
  have found := PerformerConsistency.resolve_actor _ _ _ valid
  cases i with
  | mk actor buyer seller engagement facts =>
    cases engagement <;> exact ⟨w,found⟩

def episode (r : Damages.Ref String P) : Assessment (ResponsibilityConsistency.History String P) Unit :=
  let t := moment file 2
  ⟨⟨⟨r,fun _ => i.facts,none⟩,{ref := r,market := {place := "место исполнения",currency := "RUB"},completeThrough := t,heads := []},
    ⟨r.duty,r.debtor,r.creditor,.contract,fun d => if d = t.day then some 0 else none,fun _ => .unknown⟩⟩,t,t,()⟩

def liability :=
  let a := episode file i (result file contract i).claim
  (a.history.claim.decide a.history.claim.ref.occurred a.knownThrough).liability

def actorLaw (r : Attribution String P) (status : Penalty.Liability) :=
  Witness (PerformerConsistency.model String P) (attribution file contract i) r ∧
  (conduct file contract i).resolve (moment file 2) (moment file 2) = .ok (some r) ∧
  Witness (ResponsibilityConsistency.model String P) (episode file i r.claim) status ∧
  r.claim.duty = file.work ∧ r.claim.contract = contract ∧ r.claim.creditor = file.seller ∧
  r.claim.debtor = (if (direct file i).isSome then i.actor else file.buyer)

theorem actor_exact (r : Attribution String P) (status : Penalty.Liability) :
    actorLaw file contract i r status ↔ r = result file contract i ∧ status = liability file contract i := by
  obtain ⟨attributed,found⟩ := actor_read file contract i
  constructor
  · rintro ⟨_,actual,w,_⟩
    have same := Option.some.inj (Except.ok.inj (actual.symm.trans found))
    subst r
    exact ⟨rfl,w.1⟩
  · rintro ⟨rfl,rfl⟩
    have valid : (ResponsibilityConsistency.model String P).admissible
        (episode file i (result file contract i).claim) := by
      refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_⟩
      all_goals cases role : i.engagement <;> simp [episode,result,role,ref,moment,Surety.Moment.before]
    obtain ⟨out,w⟩ := ResponsibilityConsistency.episode_realizable _ valid
    have same : out = liability file contract i := w.1
    refine ⟨attributed,found,same ▸ w,?_⟩
    cases role : i.engagement <;> simp [result,direct,role,ref]

end Obligations.Audit.BookWork
