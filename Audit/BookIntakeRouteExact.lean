import Audit.BookIntakeRoute
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


variable (z : Route Party)
local notation "U" => z.change
local notation "E" => z.estate

theorem route_exact (path : DebtPath Party) :
    route z = some path ↔ raw path = z ∧ PathOK path := by
  constructor
  · intro h
    unfold route at h
    split at h
    · next ok =>
      obtain ⟨⟨b,d⟩,run,h⟩ := Option.bind_eq_some.mp h
      rw [ok_option] at run
      split at h
      · next mode =>
        obtain ⟨time,eff,eq⟩ := Option.bind_eq_some.mp h
        cases eq
        simp only [dates,decide_eq_true_iff,consent_iff] at ok
        obtain ⟨a,c,e,f,g,i,j,k,l,m,n,o,p,q,r,s,t⟩ := ok
        exact ⟨rfl,a,c,e,f,g,i,j,run,mode,eff,k,l,m,n,o,p,q,r,s,t⟩
      contradiction
    contradiction
  rintro ⟨rfl,ok⟩
  have good : dates (raw path) = true := by
    simp only [dates,decide_eq_true_iff,consent_iff]
    exact ⟨ok.positive,ok.start,ok.clock,ok.distinct,ok.incoming,ok.different,ok.consent,
      ok.later,ok.occurred,ok.knowledge,ok.accepted,ok.visible,ok.creditor,ok.predecessor,
      ok.dated,ok.fresh,ok.journal⟩
  unfold route
  rw [if_pos good]
  apply Option.bind_eq_some.mpr
  refine ⟨(path.running,path.decision),(ok_option ..).mpr ok.posted,?_⟩
  simp only [ok.mode,if_true,ok.time,Option.bind]
  rfl

theorem route_unique (x y : DebtPath Party) (h : raw x = raw y) (a : PathOK x) (b : PathOK y) :
    x = y := Option.some.inj (((route_exact (raw y) x).mpr ⟨h,a⟩).symm.trans
      ((route_exact (raw y) y).mpr ⟨rfl,b⟩))

end Obligations.Audit.BookFill.Intake
