import Audit.BookPositiveBalance
namespace Obligations.Audit.BookPositive
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake

open Origin Versions
variable (z : Packet P B)
def checks := BookSanctions.valid z.q ∧ actorOK z.q z.actor ∧ faultOK z.q z.facts z.closed ∧
  connected z.q z.actor z.facts z.closed ∧ z.terms.clause = .prohibited ∧ linkedPrice z.bank.ledger z.price ∧
  AttemptOK z.price z.attempt ∧ routeOK z ∧ WorkOK z.job ∧ Ready z.fin z.q.reading

def testPacket := courtTest z.q && linkTest z.q z.actor z.facts z.closed &&
  decide (z.terms.clause = .prohibited) && priceCheck z.bank.ledger z.price &&
  attemptCheck z.price z.attempt && (route z.path).isSome && workTest z.job && testRest z.fin z.q.reading

theorem checks_exact : testPacket z = true ↔ checks z := by
  simp only [testPacket,checks,Bool.and_eq_true,court_exact,link_exact,decide_eq_true_iff,price_exact,attempt_exact,
    and_assoc,rest_exact,work_exact,routeOK,← route_exact]
  cases route z.path <;> simp


def usable := (processing z).isSome && testPacket z && within z

theorem usable_exact : usable z = true ↔
    (∃ v, valid z.p z.q z.terms z.hearing z.cut z.day z.cash z.onDay z.transfer z.deal v) ∧
    checks z ∧ within z = true := by
  simp only [usable,Bool.and_eq_true,checks_exact,processing,← compute_exact]
  cases compute z.p z.q z.terms z.hearing z.cut z.day z.cash z.onDay z.transfer z.deal <;> simp [and_assoc]

theorem previous : passes z = true ↔ usable z = true ∧
    z.fin.notice.active.limitationExpired.atTime z.fin.date = some true := by
  simp only [passes,usable,Bool.and_eq_true,other_exact,checks_exact,otherChecks,checks,prior_exact]
  constructor
  · rintro ⟨⟨a,b,c,d,e,f,g,h,i,j,k,l⟩,m⟩
    exact ⟨⟨⟨a,b,c,d,e,f,g,h,i,j,k⟩,m⟩,l⟩
  rintro ⟨⟨⟨a,b,c,d,e,f,g,h,i,j,k⟩,m⟩,l⟩
  exact ⟨⟨a,b,c,d,e,f,g,h,i,j,k,l⟩,m⟩

def summarize (s : Desk.Form P B) (hold : Bool) : Option Catalog.Row :=
  match Desk.readForm s with
  | none => none
  | some doc =>
    match Intake.decode doc with
    | none => none
    | some p =>
      if p.q.reading = sarbash ∧ usable p = true then some (row p hold) else none

def validForm (s : Desk.Form P B) :=
  Desk.describes s (strip z) ∧ z.q.reading = sarbash ∧ usable z = true

theorem summary_exact (s : Desk.Form P B) (hold : Bool) (v : Catalog.Row) :
    summarize s hold = some v ↔ ∃ p, validForm p s ∧ row p hold = v := by
  constructor
  · unfold summarize
    cases h : Desk.readForm s with
    | none => simp
    | some doc =>
      simp only
      cases k : Intake.decode doc with
      | none => simp
      | some p =>
        have eq := (decode_exact _ _).mp k
        subst doc
        simp only
        split
        · rename_i good
          exact fun same => ⟨p,⟨(Desk.read_exact ..).mp h,good⟩,Option.some.inj same⟩
        simp
  rintro ⟨p,⟨link,mode,ok⟩,rfl⟩
  simp [summarize,(Desk.read_exact ..).mpr link,decode_strip,mode,ok]

theorem extends_old (s : Desk.Form P B) (hold : Bool) (v : Catalog.Row) :
    Desk.summarize s hold sarbash = some v ↔ summarize s hold = some v ∧
      s.fin.notice.active.limitationExpired.atTime s.fin.date = some true := by
  rw [Desk.summary_exact,summary_exact]
  constructor
  · rintro ⟨p,⟨link,r,src,m⟩,same⟩
    have mode : p.q.reading = sarbash := by rw [← m.court]; exact src.reading
    have ok := (previous p).mp ((admission p ⟨link.2.2⟩ mode).mpr ⟨r,src,m⟩)
    have eq : p.fin = s.fin := congrArg (fun u : Desk.Form P B => u.fin) link.1
    exact ⟨⟨p,⟨link,mode,ok.1⟩,same⟩,eq ▸ ok.2⟩
  rintro ⟨⟨p,⟨link,mode,ok⟩,same⟩,expired⟩
  have eq : p.fin = s.fin := congrArg (fun u : Desk.Form P B => u.fin) link.1
  rw [← eq] at expired
  exact ⟨p,⟨link,(admission p ⟨link.2.2⟩ mode).mp ((previous p).mpr ⟨ok,expired⟩)⟩,same⟩
end Obligations.Audit.BookPositive
