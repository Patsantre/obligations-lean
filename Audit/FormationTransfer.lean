import Audit.FormationCase
import Audit.FutureAssignmentConsistency

/-! Гл. I § 1 и гл. IV § 8. Реконструкция для первоначального денежного
права. Срок исполнения не используется как дата появления требования. -/
namespace Obligations.Audit.FormationTransfer
open Formation ClaimTransfer ClaimTransfer.Future
open Surety (Moment)
open Consistency Composition
variable {P : Type} [DecidableEq P]

structure TermsFor (P : Type) where
  category : String
  exercise : ExerciseTerms
  deal : Deal String P String
  entries : Future.History String P String
  limits : Restrictions String P := {}
  deferred : Option Moment := none

def right (o : Origin P) (u : TermsFor P) : Right String P String :=
  {claim := ⟨o.target.duty,o.target.debtor,o.target.creditor,"RUB",o.principal,true,.ordinary⟩,
   contract := o.target.contract,category := u.category,arose := o.arose,
   available := o.arose,exercise := u.exercise}

theorem salePrice (s : Sale P String) (c id : String) (t : Moment)
    (a b : Statutory.Evidence) (u : TermsFor P) (item : u.category = s.item) :
    right (price s c id t a b) u = Right.salePrice s c id "RUB" t u.exercise := by
  simp [right,price,Right.salePrice,item,Sale.payment]

theorem kind (o : Origin P) (u : TermsFor P) :
    (right o u).kind u.deal.agreed =
      if u.deal.agreed.before o.arose then Kind.futureAtOrigin else Kind.existing := by
  cases h : u.deal.agreed.before o.arose <;> simp [right,Right.kind,h]

theorem beforeOrigin (o : Origin P) (u : TermsFor P) (cut seen : Moment)
    (ordered : seen.before cut = false) (complete : u.entries.register.completeThrough.before seen = false)
    (early : cut.before o.arose = true) :
    (u.deal.atTime (right o u) u.entries cut seen u.limits).map
      (fun s => (s.stage,s.file.isNone)) = .ok (.notArisen,true) :=
  noClaimBeforeOrigin _ _ _ _ _ _ ordered (by simp [right,Surety.Moment.before]) complete early

abbrev Source (P : Type) := FutureAssignmentConsistency.File String P String
def source (o : Origin P) (u : TermsFor P) : Source P :=
  ⟨u.deal,right o u,u.entries.register,u.deferred⟩

abbrev localModel (P : Type) [DecidableEq P] :=
  FutureAssignmentConsistency.model (K := String) (P := P) (I := String)

def apps (P : Type) [DecidableEq P] :
    ParagraphSources.Applications Unit (Source P) Unit Stage where
  number _ := ⟨.succession,7⟩
  part _ := Family.part (localModel P) Projection.identity id
  registered := by
    intro i
    exact .typeArg String (.typeArg P (.typeArg String
      (.arg inferInstance (.arg inferInstance (.arg inferInstance .direct)))))

def model (P : Type) [DecidableEq P] :=
  Family.model (apps P).atParagraph (localModel P).admissible (fun _ _ => True)

def supported (o : Origin P) (u : TermsFor P) (t : Moment) :=
  (localModel P).admissible ⟨source o u,t,t,()⟩

theorem registered (o : Origin P) (u : TermsFor P) (t : Moment) (h : supported o u t) :
    ∃ stage, Witness (model P) ⟨source o u,t,t,()⟩ stage ∧
      ∀ e, u.deal.stage {right o u with exercise := e} u.entries.register t t = .ok stage := by
  obtain ⟨stage,w⟩ := FutureAssignmentConsistency.future_realizable ⟨source o u,t,t,()⟩ h
  refine ⟨stage,?_,fun e => w.2 e () (.recorded _) rfl⟩
  rw [model,ParagraphSources.Applications.witness_iff,Family.witness_iff]
  exact ⟨trivial,fun _ _ => w⟩

end Obligations.Audit.FormationTransfer
