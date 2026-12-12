import Audit.SanctionDates

namespace Obligations.Audit.MeasuredSanctions
open Consistency Composition Damages CourtOffsetConsistency CourtInterestSettlement
open ResidualInterest ResidualArchive SanctionProjection SanctionJournal InterestPaymentEvidence
open Repeated.AwardsLedger (Snapshot view)
open AwardArchive (Request)
open PenaltyConsistency (CourtHistory)
open SanctionParagraphs (Index)
open LiabilityCapConsistency (History)

variable {K P I : Type} [DecidableEq K] [DecidableEq P]
variable (h : Hearing K P) (terms : TariffFile K P) (f : File K P) (r : Request)
  (s : Snapshot K P) (rows : List (Receipt K P)) (t : Terms K P) (price : DefaultInterest.Priced)
  (n z : Nat)

def full := s.ledger.file.limit = .full ∧ s.ledger.file.limitTerms = none
def supported := (DefaultInterestConsistency.model K P).admissible (interestCase s rows t price)
def attached (v : History K P) := ResidualClause.extract s.ledger.file s.cut s.known = some v

theorem exclusive (v : History K P) (found : attached s v) :
    ¬ full s ∧ ¬ supported s rows t price := by
  obtain ⟨eq,ok⟩ := (ResidualClause.extract_iff ..).mp found
  have someTerms := ok.2.1
  change v.file.limitTerms = some _ at someTerms
  rw [eq] at someTerms
  have no : ¬ full s := fun w => by rw [w.2] at someTerms; contradiction
  exact ⟨no,fun w => no ⟨w.2.2.2.2.2.2.2.2.2.1,w.2.2.2.2.2.2.2.2.2.2.1⟩⟩

def due : AmountsDue := ⟨price.awarded,n,z⟩
def uncovered := s.ledger.loss.net-price.awarded-n

abbrev Ruling (K : Type) := ClauseStatus K × (Nat → Nat)
structure Result (K P : Type) extends SanctionParagraphs.Result K P where
  ruling : History K P → Ruling K

abbrev Key (K P : Type) := Sum (Index K P) (History K P)
def date : Key K P → Surety.Moment
  | .inl i => SanctionParagraphs.date h s i
  | .inr _ => s.cut

def enabled : Index K P → Prop
  | .fine => full s
  | .interest => supported s rows t price
  | _ => True

def part : Key K P → Family.Part CourtHistory Penalty.MinimumUnitReading (Result K P)
  | .inl i =>
    let p := SanctionParagraphs.partsAt h terms s rows t price n (due price n z) i
    ⟨p.History,p.Reading,p.Rule,p.Claim,p.Finding,p.Outcome,p.localModel,p.inputs,
      fun o => p.outcome o.toResult,fun a => p.applies a ∧ enabled s rows t price i⟩
  | .inr v =>
    {Family.part (LiabilityCapConsistency.model K P) ⟨fun _ => v,fun _ => ()⟩
      (fun o : Result K P => o.ruling v) with applies := fun _ => attached s v}

def apps : ParagraphSources.Applications (Key K P) CourtHistory Penalty.MinimumUnitReading (Result K P) where
  number
    | .inl i => SanctionParagraphs.number i
    | .inr _ => ⟨.liability,8⟩
  part := part h terms s rows t price n z
  registered := by
    intro i
    cases i with
    | inl k => exact (SanctionParagraphs.appsAt h terms s rows t price n (due price n z)).registered k
    | inr _ => exact .typeArg K (.typeArg P (.arg inferInstance (.arg inferInstance .direct)))

def domain (a : Assessment CourtHistory Penalty.MinimumUnitReading) :=
  SanctionParagraphs.domain h terms f r s rows t price n a ∧
  ResidualAward.measure s.ledger.file s.cut s.known (uncovered s price n) = .ok z

def possible (_ : Assessment CourtHistory Penalty.MinimumUnitReading) (o : Result K P) :=
  let v := o.journal rows
  let p := totals rows
  o.journal = journal (due price n z) ∧
  balances (view h s) s.ledger.file t n = .ok v ∧
  (∀ c, attached s c → (o.ruling c).2 (uncovered s price n) = z) ∧
  (full s → fromFine price.awarded s.ledger.loss.net n p o.fine = v) ∧
  (supported s rows t price → ∃ i d, o.interest.interest = .ok i ∧ o.interest.damages = .ok d ∧
    fromInterest price.awarded price.accrued.amount s.ledger.loss.net n p (i,d) = v)

def model := (apps h terms s rows t price n z).dated (date h s)
  (domain h terms f r s rows t price n z) (possible h s rows t price n z)

theorem ready (ok : Linked h terms f r s rows)
    (rated : Priced (view h s) s.ledger.file t price)
    (chosen : s.range.admits (some n))
    (measured : ResidualAward.measure s.ledger.file s.cut s.known (uncovered s price n) = .ok z) :
    (model h terms f r s rows t price n z).admissible (view h s).assessment := by
  obtain ⟨inc,court⟩ := (CourtAwardEvidence.facts_exact ..).mp ok.facts
  refine ⟨⟨⟨rfl,ok,rated,chosen⟩,measured⟩,?_⟩
  intro i use
  cases i with
  | inr v => exact ((ResidualClause.extract_iff s.ledger.file s.cut s.known v).mp use).2
  | inl i =>
    cases i with
    | basis | form | tariff => exact inc
    | court => exact court
    | fine =>
      have mode : full s := use.2
      have v : (OffsetDamagesConsistency.model K P).admissible (fineCase s rows n) :=
        ⟨mode.1,mode.2,ReceiptHistory.select_checked _ _ _ _ ok.read,
          ReceiptHistory.select_checked _ _ _ _ ok.read,ReceiptHistory.select_checked _ _ _ _ ok.read,ok.value⟩
      exact v
    | interest => exact use.2
    | split _ | discharge _ => exact ⟨court.1,Nat.min_le_right _ _,trivial⟩

private theorem ruling_exists
    (measured : ResidualAward.measure s.ledger.file s.cut s.known (uncovered s price n) = .ok z) :
    ∃ ruling : History K P → Ruling K, ∀ c, attached s c →
      Witness (LiabilityCapConsistency.model K P) ⟨c,s.cut,s.known,()⟩ (ruling c) ∧
      (ruling c).2 (uncovered s price n) = z := by
  cases found : ResidualClause.extract s.ledger.file s.cut s.known with
  | none =>
    refine ⟨fun _ => (.absent,id),fun c e => ?_⟩
    unfold attached at e
    rw [found] at e
    contradiction
  | some v =>
    obtain ⟨eq,ok⟩ := (ResidualClause.extract_iff ..).mp found
    obtain ⟨out,w⟩ := LiabilityCapConsistency.limit_realizable ⟨v,s.cut,s.known,()⟩ ok
    refine ⟨fun _ => out,fun c e => ?_⟩
    have same : c = v := Option.some.inj (Eq.trans (show _ = some c from e).symm found)
    subst c
    have val := LiabilityCapConsistency.amount_result v (uncovered s price n) s.cut s.known ok
    rw [eq] at val
    exact ⟨w,(congrFun w.1.2.1 _).trans (Except.ok.inj ((ResidualAward.same _ _ _ val).symm.trans measured))⟩

private theorem baseline
    (measured : ResidualAward.measure s.ledger.file s.cut s.known (uncovered s price n) = .ok z)
    (mode : full s) :
    journal (due price n z) rows = combined price.awarded s.ledger.loss.net n (totals rows) := by
  have fullResult : s.ledger.file.boundedDamages (uncovered s price n) s.cut s.known =
      .ok (uncovered s price n) := by
    simp only [File.boundedDamages,mode.2,mode.1]
    rfl
  rw [Except.ok.inj (measured.symm.trans (ResidualAward.same _ _ _ fullResult))]
  rfl

theorem realizable : JointlyRealizable (model h terms f r s rows t price n z) := by
  intro a input
  obtain ⟨⟨⟨eq,ok,rated,chosen⟩,measured⟩,localOk⟩ := input
  subst a
  obtain ⟨tariff,court,_⟩ := (CourtCappedHistory.numeric_available (view h s) terms s.ledger.file
    ok.facts ok.rangeOk n).mp chosen
  have clock : s.known.before s.cut = false := ((CourtAwardEvidence.facts_exact ..).mp ok.facts).2.1
  obtain ⟨ruling,rules⟩ := ruling_exists s price n z measured
  have fineExists : ∃ fine, full s →
      Witness (OffsetDamagesConsistency.model K P) (fineCase s rows n) fine := by
    by_cases mode : full s
    · have adm : (OffsetDamagesConsistency.model K P).admissible (fineCase s rows n) :=
        localOk (.inl .fine) ⟨trivial,mode⟩
      obtain ⟨v,w⟩ := OffsetDamagesConsistency.offset_realizable _ adm
      exact ⟨v,fun _ => w⟩
    · exact ⟨(0,0),fun m => False.elim (mode m)⟩
  have interestExists : ∃ out, supported s rows t price →
      Witness (DefaultInterestConsistency.model K P) (interestCase s rows t price) out := by
    by_cases mode : supported s rows t price
    · obtain ⟨v,w⟩ := DefaultInterestConsistency.interest_realizable (interestCase s rows t price) mode
      exact ⟨v,fun _ => w⟩
    · exact ⟨⟨t.account.ref,t.account.currency,price.accrued,.error .scope,.error .scope⟩,
        fun m => False.elim (mode m)⟩
  obtain ⟨fine,fw⟩ := fineExists
  obtain ⟨out,iw⟩ := interestExists
  have read : balances (view h s) s.ledger.file t n = .ok (journal (due price n z) rows) :=
    (raw_iff _ _ _ _ _ _ _ _ _ ok rated _).mpr ⟨z,measured,rfl⟩
  have both := converge price.awarded price.accrued.amount s.ledger.loss.net n (totals rows)
  refine ⟨⟨⟨fine,out,journal (due price n z)⟩,ruling⟩,?_⟩
  apply (ParagraphSources.Applications.dated_iff ..).mpr
  refine ⟨⟨rfl,read,fun c e => (rules c e).2,?_,?_⟩,?_⟩
  · intro mode
    exact (congrArg (fromFine price.awarded s.ledger.loss.net n (totals rows))
      (fine_value _ _ _ _ (fw mode))).trans (both.1.trans (baseline s rows price n z measured mode).symm)
  · intro mode
    obtain ⟨left,right⟩ := interest_value _ _ _ _ _ (iw mode)
    have m : full s := ⟨mode.2.2.2.2.2.2.2.2.2.1,mode.2.2.2.2.2.2.2.2.2.2.1⟩
    exact ⟨_,_,left,right,both.2.trans (baseline s rows price n z measured m).symm⟩
  · intro k use
    cases k with
    | inr v => exact (rules v use).1
    | inl i =>
      cases i with
      | basis | form | tariff => exact tariff
      | court => exact court
      | fine => exact fw use.2
      | interest => exact iw use.2
      | split l => exact ((Composition.witness_iff ..).mp
          (assigned rows l (due price n z) s.cut s.known clock use.1)).1
      | discharge l => exact ((Composition.witness_iff ..).mp
          (assigned rows l (due price n z) s.cut s.known clock use.1)).2.1

variable (limits : SanctionDates.Limits)

def Verified : Option Nat → Prop
  | none => ResidualInterest.Outcome h f t price terms r s rows none
  | some a => ∃ b,
    let m := model h terms f r s rows t price a b
    let assessment := (view h s).assessment
    m.admissible assessment ∧ ∃ o, Witness m assessment o ∧
      SanctionDates.fits r.observed limits (o.journal rows)

def allowed (x : Option Nat) :=
  s.range.admits x ∧ match x with
  | none => r.observed.gapAllowed
  | some a => ∃ b, ResidualAward.measure s.ledger.file s.cut s.known (uncovered s price a) = .ok b ∧
      SanctionDates.fits r.observed limits (journal (due price a b) rows)

theorem exact_result (ok : Linked h terms f r s rows)
    (rated : Priced (view h s) s.ledger.file t price) (x : Option Nat) :
    Verified h terms f r s rows t price limits x ↔ allowed r s rows price limits x := by
  cases x with
  | none =>
    have eq := ResidualArchive.verified_iff _ _ _ _ _ _ ok none
    simpa only [Verified,ResidualInterest.Outcome,allowed,ResidualArchive.Verified,
      ResidualAward.allowed,ok.observed] using eq
  | some a =>
    constructor
    · rintro ⟨b,adm,o,w,check⟩
      have cert := (ParagraphSources.Applications.dated_iff ..).mp w
      exact ⟨adm.1.1.2.2.2,b,adm.1.2,cert.1.1 ▸ check⟩
    · rintro ⟨chosen,b,bound,check⟩
      have adm := ready _ _ _ _ _ _ _ _ _ _ ok rated chosen bound
      obtain ⟨o,w⟩ := realizable _ _ _ _ _ _ _ _ _ _ _ adm
      refine ⟨b,adm,o,w,?_⟩
      rw [((ParagraphSources.Applications.dated_iff ..).mp w).1.1]
      exact check

theorem clause_visible (ok : Linked h terms f r s rows)
    (rated : Priced (view h s) s.ledger.file t price)
    (c : History K P) (found : attached s c) :
    Verified h terms f r s rows t price limits (some n) ↔
      s.range.admits (some n) ∧ SanctionDates.fits r.observed limits
        (journal (due price n (min (uncovered s price n) (LiabilityCapConsistency.effectiveCeiling c))) rows) := by
  obtain ⟨eq,valid⟩ := (ResidualClause.extract_iff ..).mp found
  have amount := LiabilityCapConsistency.amount_result c (uncovered s price n) s.cut s.known valid
  rw [eq] at amount
  rw [exact_result _ _ _ _ _ _ _ _ _ ok rated]
  simp only [allowed,ResidualAward.same _ _ _ amount,Except.ok.injEq]
  constructor
  · rintro ⟨a,b,rfl,w⟩
    exact ⟨a,w⟩
  · exact fun w => ⟨w.1,_,rfl,w.2⟩

end Obligations.Audit.MeasuredSanctions
