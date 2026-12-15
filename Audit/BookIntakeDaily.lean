import Audit.BookIntakeActor
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

variable (q : BookSanctions.Case Id Party) (u : PerformerConsistency.History Id Party)
  (f : Moment → Responsibility.Facts Id) (closed : Option Moment)

def faultTest :=
  let ref := (BookSanctions.file q).ref
  let incident := (BookSanctions.account q).incident
  decide (incident.debtId = ref.duty ∧ incident.debtor = ref.debtor ∧
    incident.creditor = ref.creditor ∧ q.interest.knownThrough.before q.interest.cut = false ∧
    (BookSanctions.file q).completeThrough.before q.interest.cut = false ∧
    q.interest.cut.before ref.occurred = false)

theorem fault_exact : faultTest q = true ↔ faultOK q f closed := by
  rw [faultTest,decide_eq_true_iff]
  exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩

private def through : Nat → List Nat
  | 0 => []
  | n+1 => n :: through n

private theorem covers (n d : Nat) : d ∈ through n ↔ d < n := by
  induction n with
  | zero => simp [through]
  | succ n ih => rw [through,List.mem_cons,ih]; omega

def dayTest :=
  decide (found q f closed = charged q) &&
    (through (q.interest.cut.day + 1)).all fun d =>
      decide ((BookSanctions.file q).ref.occurred.day < d →
        ((claim q f closed).decide ⟨d,0⟩ q.interest.knownThrough).liability =
          (BookSanctions.account q).incident.responsibleOn d)

theorem days_exact : dayTest q f closed = true ↔
    examined q f closed (found q f closed) = billed q := by
  rw [daily]
  simp only [dayTest,Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true,covers]
  exact ⟨fun h => ⟨h.1,fun d lo hi => h.2 d (Nat.lt_succ_of_le hi) lo⟩,
    fun h => ⟨h.1,fun d hi lo => h.2 d lo (Nat.le_of_lt_succ hi)⟩⟩

def actorResult : PerformanceActors.Attribution Id Party :=
  match u.act.service.role, u.direct with
  | .employee,_ => ⟨u.act.ref,.employee⟩
  | .thirdParty _,none => ⟨u.act.ref,.entrusted⟩
  | .thirdParty _,some k => ⟨{u.act.ref with debtor := u.act.performer},.directByLaw k⟩

def actorRef := (actorResult u).claim

def linkTest :=
  actorTest u q.interest.cut q.interest.knownThrough && faultTest q &&
    decide (actorRef u = (BookSanctions.file q).ref) && dayTest q f closed

theorem link_exact : linkTest q u f closed = true ↔
    actorOK q u ∧ faultOK q f closed ∧ connected q u f closed := by
  have same (a) (w : Witness (PerformerConsistency.model Id Party) (actorAt q u) a) :
      a.claim = actorRef u := by
    rw [w.1]
    rfl
  simp only [linkTest,Bool.and_eq_true,actor_exact,fault_exact q f closed,
    decide_eq_true_iff,days_exact,and_assoc]
  constructor
  · rintro ⟨ok,h,eq,d⟩
    obtain ⟨a,w⟩ := PerformerConsistency.actor_realizable (actorAt q u) ok
    exact ⟨ok,h,⟨a,w,(same a w).trans eq⟩,d⟩
  rintro ⟨ok,h,⟨a,w,eq⟩,d⟩
  exact ⟨ok,h,(same a w).symm.trans eq,d⟩

end Obligations.Audit.BookFill.Intake
