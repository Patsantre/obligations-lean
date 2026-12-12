import Audit.SanctionJournal
import Audit.DatedApplications

namespace Obligations.Audit.SanctionParagraphs
open Consistency Composition Damages CourtOffsetConsistency CourtInterestSettlement
open ResidualInterest ResidualArchive SanctionProjection SanctionJournal InterestPaymentEvidence
open Repeated.AwardsLedger (Snapshot view)
open AwardArchive (Request)
open PenaltyConsistency (CourtHistory)
open PaymentDischargeConsistency (forDistribution)
open Surety (Moment)

variable {K P I : Type} [DecidableEq K] [DecidableEq P]
variable (h : Hearing K P) (terms : TariffFile K P) (f : File K P) (r : Request)
  (s : Snapshot K P) (rows : List (Receipt K P)) (t : Terms K P) (price : DefaultInterest.Priced)
  (n : Nat)

inductive Index (K P : Type) where
  | basis | form | tariff | court | fine | interest
  | split (l : Line K P) | discharge (l : Line K P)

def number : Index K P → Paragraphs.Paragraph
  | .basis => ⟨.security,1⟩
  | .form => ⟨.security,2⟩
  | .tariff => ⟨.security,3⟩
  | .court => ⟨.security,4⟩
  | .fine => ⟨.liability,2⟩
  | .interest => ⟨.liability,3⟩
  | .split _ => ⟨.performance,14⟩
  | .discharge _ => ⟨.termination,1⟩

def date : Index K P → Moment
  | .basis | .form | .tariff => h.ref.occurred
  | _ => s.cut

structure Result (K P : Type) where
  fine : Nat × Nat
  interest : DefaultInterest.Claims K P
  journal : Journal K P

def due : AmountsDue := ⟨price.awarded,n,s.ledger.loss.net-price.awarded-n⟩

def partsAt (initial : AmountsDue) : Index K P → Family.Part CourtHistory Penalty.MinimumUnitReading (Result K P)
  | .basis | .form | .tariff => Family.part PenaltyConsistency.model
      ⟨fun _ => terms.toHistory,fun _ => ()⟩ (fun _ => some h.assessment.history.accrued)
  | .court => Family.part PenaltyConsistency.court Projection.identity (fun _ => some n)
  | .fine => Family.part (OffsetDamagesConsistency.model K P)
      ⟨fun _ => (fineCase s rows n).history,fun _ => ()⟩ Result.fine
  | .interest => Family.part (DefaultInterestConsistency.model K P)
      ⟨fun _ => history t price s rows,fun _ => ()⟩ Result.interest
  | .split l =>
    {Family.part PaymentConsistency.distribution
      ⟨fun _ => forDistribution.facts (facts l initial),fun _ => ()⟩
      (fun o : Result K P => shares l o.journal) with applies := fun _ => active rows l}
  | .discharge l =>
    {Family.part PaymentDischargeConsistency.settlement
      ⟨fun _ => facts l initial,fun _ => ()⟩
      (fun o : Result K P => book l o.journal) with applies := fun _ => active rows l}

def appsAt (initial : AmountsDue) : ParagraphSources.Applications (Index K P) CourtHistory Penalty.MinimumUnitReading (Result K P) where
  number := number
  part := partsAt h terms s rows t price n initial
  registered := by
    intro i
    cases i with
    | basis => exact tariff_registered (K := K) (P := P) 1 (.inl rfl)
    | form => exact tariff_registered (K := K) (P := P) 2 (.inr (.inl rfl))
    | tariff => exact tariff_registered (K := K) (P := P) 3 (.inr (.inr rfl))
    | court => exact (CourtOffsetConsistency.registered (K := K) (P := P)).1
    | fine => exact (CourtOffsetConsistency.registered (K := K) (P := P)).2
    | interest => exact .typeArg K (.typeArg P (.arg inferInstance (.arg inferInstance .direct)))
    | split _ => exact AwardCredits.registered.1
    | discharge _ => exact AwardCredits.registered.2

def parts := partsAt h terms s rows t price n (due s price n)
def apps := appsAt h terms s rows t price n (due s price n)

def domain (a : Assessment CourtHistory Penalty.MinimumUnitReading) :=
  a = (view h s).assessment ∧ Linked h terms f r s rows ∧
  Priced (view h s) s.ledger.file t price ∧ s.range.admits (some n)

def possible (_ : Assessment CourtHistory Penalty.MinimumUnitReading) (o : Result K P) :=
  let v := o.journal rows
  let p := totals rows
  o.journal = journal (due s price n) ∧
  balances (view h s) s.ledger.file t n = .ok v ∧
  fromFine price.awarded s.ledger.loss.net n p o.fine = v ∧
  ∃ i d, o.interest.interest = .ok i ∧ o.interest.damages = .ok d ∧
    fromInterest price.awarded price.accrued.amount s.ledger.loss.net n p (i,d) = v

def model := (apps h terms s rows t price n).dated (date h s)
  (domain h terms f r s rows t price n) (possible h s rows t price n)

theorem ready (ok : Linked h terms f r s rows)
    (rated : Priced (view h s) s.ledger.file t price)
    (valid : (DefaultInterestConsistency.model K P).admissible (interestCase s rows t price))
    (chosen : s.range.admits (some n)) :
    (model h terms f r s rows t price n).admissible (view h s).assessment := by
  obtain ⟨inc,court⟩ := (CourtAwardEvidence.facts_exact ..).mp ok.facts
  have full : s.ledger.file.limit = .full := valid.2.2.2.2.2.2.2.2.2.1
  have noTerms : s.ledger.file.limitTerms = none := valid.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨⟨rfl,ok,rated,chosen⟩,?_⟩
  intro i _
  cases i with
  | basis | form | tariff => exact inc
  | court => exact court
  | fine =>
    have v : (OffsetDamagesConsistency.model K P).admissible (fineCase s rows n) :=
      ⟨full,noTerms,ReceiptHistory.select_checked _ _ _ _ ok.read,
        ReceiptHistory.select_checked _ _ _ _ ok.read,ReceiptHistory.select_checked _ _ _ _ ok.read,ok.value⟩
    exact v
  | interest => exact valid
  | split _ | discharge _ => exact ⟨court.1,Nat.min_le_right _ _,trivial⟩

theorem realizable : JointlyRealizable (model h terms f r s rows t price n) := by
  intro a input
  obtain ⟨⟨rfl',ok,rated,chosen⟩,localOk⟩ := input
  subst a
  have valid : (DefaultInterestConsistency.model K P).admissible (interestCase s rows t price) :=
    localOk .interest trivial
  have clock : s.known.before s.cut = false := ((CourtAwardEvidence.facts_exact ..).mp ok.facts).2.1
  obtain ⟨tariff,court,_⟩ := (CourtCappedHistory.numeric_available (view h s) terms s.ledger.file
    ok.facts ok.rangeOk n).mp chosen
  obtain ⟨fine,out,i,d,v,fw,iw,left,right,first,second,read⟩ :=
    reconcile _ _ _ _ _ _ _ _ ok rated valid n
  have same : v = journal (due s price n) rows := by
    rw [← first,fine_value _ _ _ _ fw]
    exact (converge price.awarded price.accrued.amount s.ledger.loss.net n (totals rows)).1
  rw [same] at first second read
  refine ⟨⟨fine,out,journal (due s price n)⟩,?_⟩
  apply (ParagraphSources.Applications.dated_iff ..).mpr
  refine ⟨⟨rfl,read,first,i,d,left,right,second⟩,?_⟩
  intro k activeNow
  cases k with
  | basis | form | tariff => exact tariff
  | court => exact court
  | fine => exact fw
  | interest => exact iw
  | split l => exact ((Composition.witness_iff ..).mp
      (assigned rows l (due s price n) s.cut s.known clock activeNow)).1
  | discharge l => exact ((Composition.witness_iff ..).mp
      (assigned rows l (due s price n) s.cut s.known clock activeNow)).2.1

theorem final_balance (a : Assessment CourtHistory Penalty.MinimumUnitReading) (o : Result K P)
    (w : Witness (model h terms f r s rows t price n) a o) :
    o.journal rows = combined price.awarded s.ledger.loss.net n (totals rows) := by
  rw [((ParagraphSources.Applications.dated_iff ..).mp w).1.1]
  rfl

end Obligations.Audit.SanctionParagraphs
