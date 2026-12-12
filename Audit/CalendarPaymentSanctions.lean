import Audit.CalendarPaymentInterest
import Audit.CourtInterestSettlement

namespace Obligations.Audit.CalendarPaymentSanctions
open Consistency DatedPaymentConsistency PaymentAllocation CalendarPaymentHistory CalendarPaymentInterest
open Damages CourtOffsetConsistency CourtCappedAward CourtInterestSettlement

/-- Параметры процентной ведомости одного из двух долгов. -/
structure Debt (K P : Type) where
  side : Side
  contract : K
  duty : K
  episode : K
  currency : K
  district : K
  debtor : P
  creditor : P
  opened : Nat
  horizon : Surety.Moment
  rates : DefaultInterest.Rates K
  liability : Nat → Penalty.Liability

def Debt.account (d : Debt K P) (c : Case) (last : Book) :=
  DefaultInterest.ofInstallments d.contract d.episode d.currency d.district
    (principalSchedule c d.side d.duty d.debtor d.creditor d.opened last)
    (max d.opened (dueDay c d.side) + 1) d.horizon d.rates d.liability

private theorem chronological_units (events : List Event) (m : Nat) (ordered : chronological events) :
    chronological (events.map (fun e => e.inUnits m)) := by
  induction events with
  | nil => trivial
  | cons e es ih =>
    refine ⟨?_,ih ordered.2⟩
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact ordered.1 r hr

/-- Две процентные ведомости одного дела дают согласованную базу по каждой дате,
если журнал допускает точное проведение в обеих единицах. -/
theorem account_base_units_agree (d : Debt K P) (c : Case) (events : List Event)
    (ordered : chronological events) (k n : Nat) (hk : 0 < k) (hn : 0 < n)
    (left : replay c (bookInUnits ⟨c.balances,0,fun _ => []⟩ k)
      (events.map (fun e => e.inUnits k)) = .ok x)
    (right : replay c (bookInUnits ⟨c.balances,0,fun _ => []⟩ n)
      (events.map (fun e => e.inUnits n)) = .ok y) (day : Nat) :
    let scaled := fun m => {c with balances := CalendarPaymentFamily.scaleAmounts m c.balances}
    ((d.account (scaled k) x).incident.breachOn day).map (n*·) =
      ((d.account (scaled n) y).incident.breachOn day).map (k*·) := by
  intro scaled
  have bridge (m : Nat) (book : Book)
      (run : replay c (bookInUnits ⟨c.balances,0,fun _ => []⟩ m)
        (events.map (fun e => e.inUnits m)) = .ok book) :
      dailyBase (scaled m) d.side d.opened (events.map (fun e => e.inUnits m)) day =
        .ok ((d.account (scaled m) book).incident.breachOn day) :=
    dailyBase_exact (scaled m) d.side d.contract d.duty d.episode d.currency d.district
      d.debtor d.creditor d.opened d.horizon d.rates d.liability
      ((replay_exact ..).mp run) (chronological_units events m ordered) day
  obtain ⟨a,b,ha,hb,same⟩ := daily_base_units_agree c events ordered d.side d.opened day k n hk hn left right
  rw [Except.ok.inj ((bridge k x left).symm.trans ha),Except.ok.inj ((bridge n y right).symm.trans hb)]
  exact same

structure FixedTerms (K P : Type) where
  ref : Ref K P
  currency : K
  clause : Penalty.Clause K
  agreed : Nat
  statutory : Nat
  statuteApplies : Bool
  mayIncrease : Bool
  fixedClause : clause.tariff = PenaltyConsistency.fixed agreed

/-- Берутся условия тарифа из дела. Событие нарушения, его участники,
дневная база и ответственность берутся из той же истории, что у процентов. -/
def Debt.tariff (d : Debt K P) (c : Case) (last : Book) (terms : FixedTerms K P) : TariffFile K P :=
  ⟨⟨(d.account c last).incident,terms.clause,terms.agreed,terms.statutory,terms.statuteApplies,
    terms.mayIncrease,terms.fixedClause⟩,terms.ref,terms.currency⟩

variable [DecidableEq K] [DecidableEq P]

def assess (c : Case) (events : List Event) (d : Debt K P)
    (h : Hearing K P) (terms : FixedTerms K P) (f : File K P)
    (pricing : DefaultInterest.Pricing K P) (relation : DefaultInterest.Arrangement K P) :=
  (replay c ⟨c.balances,0,fun _ => []⟩ (visible h.assessment.cut events)).map fun last =>
    filedBalances h (d.tariff c last terms) f (d.account c last) pricing relation

private theorem mode_required (h : Hearing K P) (f : File K P) (fine : Nat)
    (account : DefaultInterest.Account K P) (pricing : DefaultInterest.Pricing K P)
    (r : DefaultInterest.Arrangement K P)
    (ok : jointBalances h f fine account pricing r = .ok amounts) :
    r.ref = f.ref ∧ r.mode = .together ∧ r.applies.atTime h.assessment.knownThrough = some true := by
  by_cases scope : r.ref = f.ref
  · by_cases mode : r.mode = .together
    · by_cases active : r.applies.atTime h.assessment.knownThrough = some true
      · exact ⟨scope,mode,active⟩
      · simp [jointBalances,scope,mode,active,bind,Except.bind,MonadExceptOf.throw,pure,Except.pure] at ok
    · simp [jointBalances,scope,mode,bind,Except.bind,MonadExceptOf.throw,pure,Except.pure] at ok
  · simp [jointBalances,scope,bind,Except.bind,MonadExceptOf.throw,pure,Except.pure] at ok

theorem assessment_requires (c : Case) (events : List Event) (d : Debt K P)
    (h : Hearing K P) (terms : FixedTerms K P) (f : File K P)
    (p : DefaultInterest.Pricing K P) (r : DefaultInterest.Arrangement K P)
    (ok : assess c events d h terms f p r = .ok (.ok amounts)) :
    (∃ last, Trace c ⟨c.balances,0,fun _ => []⟩ (visible h.assessment.cut events) last) ∧ r.ref = f.ref ∧
      r.mode = .together ∧ r.applies.atTime h.assessment.knownThrough = some true := by
  unfold assess at ok
  cases run : replay c ⟨c.balances,0,fun _ => []⟩ (visible h.assessment.cut events) with
  | error err => simp [run,Except.map] at ok
  | ok last =>
    refine ⟨⟨last,(replay_exact ..).mp run⟩,?_⟩
    simp only [run,Except.map,Except.ok.injEq,filedBalances] at ok
    cases fine : h.readWithTariff (d.tariff c last terms) f with
    | error err => simp [fine,Except.mapError,bind,Except.bind] at ok
    | ok n =>
      cases facts : CourtAwardEvidence.checkFacts h (d.tariff c last terms) with
      | error err => simp [fine,facts,Except.mapError,bind,Except.bind] at ok
      | ok u =>
        apply mode_required h f n (d.account c last) p r
        simpa [fine,facts,Except.mapError,bind,Except.bind] using ok

theorem calendar_filed_joint (c : Case) (events : List Event) (d : Debt K P)
    (h : Hearing K P) (terms : FixedTerms K P) (f : File K P)
    (pricing : DefaultInterest.Pricing K P) (r : DefaultInterest.Arrangement K P)
    (trace : Trace c ⟨c.balances,0,fun _ => []⟩ (visible h.assessment.cut events) last) (ordered : chronological (visible h.assessment.cut events))
    (l : InterestLedger h f (d.account c last) pricing r)
    (filed : h.readWithTariff (d.tariff c last terms) f = .ok fine)
    (facts : CourtAwardEvidence.checkFacts h (d.tariff c last terms) = .ok ()) :
    Composition.Witness PenaltyConsistency.model (h.tariffAssessment (d.tariff c last terms))
        (some h.assessment.history.accrued) ∧
    Composition.Witness PenaltyConsistency.court h.assessment (some fine) ∧
    assess c events d h terms f pricing r = .ok (.ok (l.predicted fine)) ∧
    (∀ day, dailyBase c d.side d.opened (visible h.assessment.cut events) day =
      .ok ((d.tariff c last terms).incident.breachOn day)) := by
  let e : Evidence h (d.tariff c last terms) f fine := ⟨l.toLedger,filed,facts⟩
  obtain ⟨tariff,court,result,run,eq,_⟩ := filed_joint h _ f e _ pricing r l.same l.mode l.inForce
    l.priced l.bound l.receipts
  refine ⟨tariff,court,?_,dailyBase_exact c d.side d.contract d.duty d.episode d.currency d.district
    d.debtor d.creditor d.opened d.horizon d.rates d.liability trace ordered⟩
  simp only [assess,(replay_exact ..).mpr trace,Except.map,Except.ok.injEq,run]
  exact eq

section Examples
open CourtAwardHistory.Examples

private def contracts : Case := ⟨{},⟨0,1,by decide⟩,⟨0,4,by decide⟩,
  .unsecured,.unsecured,.absent,⟨1100,100⟩,0⟩
private def events : List Event := [⟨⟨1,0⟩,100,.atPayment .first⟩]
private def docket : Hearing String String :=
  {hearing with
    ref := {hearing.ref with occurred := ⟨2,0⟩},throughTime := ⟨2,0⟩,
    assessment := {hearing.assessment with cut := ⟨4,0⟩,knownThrough := ⟨4,0⟩}}
private def tariff : FixedTerms String String :=
  ⟨docket.ref,terms.currency,terms.clause,terms.agreed,terms.statutory,terms.statuteApplies,
    terms.mayIncrease,terms.fixedClause⟩
private def file : File String String :=
  let f := (afterDecision 16 16).ledger.file
  let award : PenaltyAward String String := ⟨docket.ref,docket.currency,.offset,⟨40,40,16⟩,⟨2,0⟩,⟨4,0⟩⟩
  {f with ref := docket.ref,receipts := [],penalty := some award}
private def debt : Debt String String :=
  ⟨.first,docket.ref.contract,docket.ref.duty,docket.ref.episode,docket.currency,"округ",
    docket.ref.debtor,docket.ref.creditor,0,⟨4,0⟩,
    ⟨0,1,docket.currency,fun _ => .common,fun _ _ _ => none,fun _ => some 3650,
      fun _ _ _ => none,fun _ => none⟩,fun _ => .liable⟩
private def roundedDay (m : Nat) (rounding : CurrencyClause.Rounding) :=
  let c := {contracts with balances := CalendarPaymentFamily.scaleAmounts m ⟨600,100⟩}
  (replay c ⟨c.balances,0,fun _ => []⟩ (events.map (fun e => e.inUnits m))).map fun last =>
    let account := {debt.account c last with rounding}
    (account.accrued ⟨2,0⟩ ⟨2,0⟩).map (·.amount)

example : roundedDay 1 .exact = .ok (.error .rounding) ∧
    roundedDay 2 .exact = .ok (.ok 1) ∧
    roundedDay 1 .agreedHalfUp = .ok (.ok 1) ∧
    roundedDay 2 .agreedHalfUp = .ok (.ok 1) := ⟨rfl,rfl,rfl,rfl⟩

private def arrangement : DefaultInterest.Arrangement String String :=
  ⟨docket.ref,.agreement "условие о совместном взыскании",.together,.decided true ⟨1,0⟩⟩
private def read (r : DefaultInterest.Arrangement String String) :=
  assess contracts events debt docket tariff file {} r

example : read arrangement = .ok (.ok ⟨3,16,1⟩) ∧
    read {arrangement with mode := .choice} = .ok (.error .penaltyTerms) ∧
    read {arrangement with applies := .decided true ⟨5,0⟩} = .ok (.error .penaltyTerms) := by
  exact ⟨rfl,rfl,rfl⟩

private def detail : CourtArchiveRealization.Detail := ⟨⟨⟨4,0⟩,⟨4,0⟩,20⟩,some 16,some 4⟩

private def detailed (mode : DefaultInterest.Mode) (expected : AmountsDue) :=
  (replay contracts ⟨contracts.balances,0,fun _ => []⟩ events).map fun last =>
    checkInterestDetails docket file 16 (debt.account contracts last) {} {arrangement with mode}
      (fun _ actual => decide (actual = expected)) [detail]

example : detailed .together ⟨3,16,1⟩ = .ok (.ok true) ∧
    detailed .together ⟨3,16,4⟩ = .ok (.ok false) ∧
    detailed .choice ⟨3,16,1⟩ = .ok (.error .penaltyTerms) := ⟨rfl,rfl,rfl⟩

example :
    ((replay contracts ⟨contracts.balances,0,fun _ => []⟩ events).map fun last =>
      (CourtArchiveRealization.reviewDetails docket (debt.tariff contracts last tariff) file [detail]).map fun result =>
        result.outcomes.contains (16,.confirmed)) = .ok (.ok true) := rfl

end Examples
end Obligations.Audit.CalendarPaymentSanctions
