import Audit.DatedJoin
import Audit.DeliveryParagraphs
import Audit.LossReview
import Audit.MeasuredSearch

namespace Obligations.Audit.LossParagraphs
open Consistency Composition Damages CourtOffsetConsistency CourtInterestSettlement
open ResidualInterest ResidualArchive InterestPaymentEvidence LossReview
open Repeated.AwardsLedger (Snapshot view)
open AwardArchive (Request)
open PenaltyConsistency (CourtHistory)
open MeasuredSanctions (Result)
open ParagraphSources.Applications (joined_domain joined_iff dated_iff)

variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (h : Hearing K P) (terms : TariffFile K P) (f : File K P) (r : Request)
  (s : Snapshot K P) (rows : List (Receipt K P)) (t : Terms K P) (price : DefaultInterest.Priced)
  (n z : Nat)

theorem valuation (ok : Linked h terms f r s rows) :
    s.ledger.file.assessLoss rows s.cut s.known = .ok s.ledger.loss :=
  (DeliveryParagraphs.restoration_valuation s.ledger.file rows s.cut s.known).symm.trans ok.value

abbrev Index (K P : Type) := FullDamagesConsistency.History K P ⊕ CreditorFaultConsistency.History K P

def parts : Index K P → Family.Part CourtHistory Penalty.MinimumUnitReading (Loss × Nat)
  | .inl c =>
    {Family.part (FullDamagesConsistency.model K P (K × Nat))
      ⟨fun _ => c,fun _ => ()⟩ id with applies := fun _ => c.file = s.ledger.file ∧
        (FullDamagesConsistency.model K P (K × Nat)).admissible ⟨c,s.cut,s.known,()⟩}
  | .inr c =>
    {Family.part (CreditorFaultConsistency.model K P)
      ⟨fun _ => c,fun _ => ()⟩ (fun u : Loss × Nat => (c.basis.power,c.net-u.1.net)) with
        applies := fun _ => aligned s.ledger.file rows s.cut s.known c}

def apps : ParagraphSources.Applications (Index K P) CourtHistory Penalty.MinimumUnitReading (Loss × Nat) where
  number
    | .inl _ => ⟨.liability,0⟩
    | .inr _ => ⟨.liability,12⟩
  part := parts s rows
  registered := by
    intro k
    cases k with
    | inl _ => exact .typeArg K (.typeArg P (.arg inferInstance (.arg inferInstance (.typeArg (K × Nat) .direct))))
    | inr _ => exact .typeArg K (.typeArg P (.arg inferInstance (.arg inferInstance .direct)))

def possible (_ : Assessment CourtHistory Penalty.MinimumUnitReading) (u : Loss × Nat) :=
  FullDamagesFiles.position s.ledger.file s.cut s.known = .ok u ∧
  (FullDamagesFiles.full s.ledger.file s.cut s.known →
    Witness (FullDamagesFiles.model K P (K × Nat)) ⟨s.ledger.file,s.cut,s.known,()⟩ (.ok u)) ∧
  ∀ c, aligned s.ledger.file rows s.cut s.known c →
    u.1.net = c.order.remaining ∧ c.prior + (c.net-u.1.net) = c.order.base-u.1.net

def recalculate (u : Loss × Nat) :=
  let p := totals rows
  let next := price.awarded+n+z
  let total := SanctionProjection.revise (0,u.2) u.1.net p.damages next (p.interest+p.penalty)
  SanctionProjection.distribute price.awarded n p total

def agree (_ : Assessment CourtHistory Penalty.MinimumUnitReading) (o : Result K P) (u : Loss × Nat) :=
  u.1 = s.ledger.loss ∧
  ResidualAward.measure s.ledger.file s.cut s.known (u.1.net-price.awarded-n) = .ok z ∧
  recalculate rows price n z u = o.journal rows

def model := (MeasuredSanctions.apps h terms s rows t price n z).joined (apps s rows)
  (MeasuredSanctions.date h s) (fun _ => s.cut)
  (MeasuredSanctions.domain h terms f r s rows t price n z)
  (MeasuredSanctions.possible h s rows t price n z) (possible s rows) (agree s rows price n z)

theorem recompute (loss : Loss) :
    recalculate rows price n z (position rows loss) =
      SanctionJournal.journal (MeasuredSanctions.due price n z) rows := by
  let p := totals rows
  let next := price.awarded+n+z
  have bal : 0 + (position rows loss).2 = loss.net-p.damages := Nat.zero_add _
  have amount := SanctionProjection.revise_exact (0,(position rows loss).2) loss.net p.damages
    next (p.interest+p.penalty) bal
  have bound : max (price.awarded+n) next = next := by dsimp only [next]; omega
  have sum : p.damages+(p.interest+p.penalty) = p.total := by unfold AmountsDue.total; omega
  have eq := SanctionProjection.distribute_exact price.awarded next n p
  rw [bound] at eq
  rw [sum] at amount
  change SanctionProjection.distribute price.awarded n p
    (SanctionProjection.revise (0,(position rows loss).2) loss.net p.damages next (p.interest+p.penalty)) = _
  rw [amount,eq]
  unfold SanctionProjection.combined
  rw [show next-price.awarded-n = z by dsimp only [next]; omega]
  rfl

variable (a : Assessment CourtHistory Penalty.MinimumUnitReading)

theorem same_domain :
    (model h terms f r s rows t price n z).admissible a ↔
      (MeasuredSanctions.model h terms f r s rows t price n z).admissible a := by
  unfold model
  rw [joined_domain]
  refine ⟨And.left,fun old => ⟨old,old.1,?_⟩⟩
  have eq := old.1.1.1
  subst a
  intro k use
  cases k with
  | inl _ => exact use.2
  | inr _ => exact use.2.2.2.1

theorem verified_loss (ok : Linked h terms f r s rows)
    (dom : Assessment CourtHistory Penalty.MinimumUnitReading → Prop) :
    Witness ((apps s rows).dated (fun _ => s.cut) dom (possible s rows))
      (view h s).assessment (position rows s.ledger.loss) := by
  have value := valuation _ _ _ _ _ _ ok
  have pos := position_exact _ _ _ _ _ ok.read value
  apply (dated_iff ..).mpr
  refine ⟨⟨pos,?_,?_⟩,?_⟩
  · intro full
    exact (FullDamagesFiles.witness_exact (A := K × Nat) ⟨s.ledger.file,s.cut,s.known,()⟩ full _).mpr pos.symm
  · intro c linked
    exact (credit _ _ _ _ _ value c linked).2
  · intro k use
    cases k with
    | inl c => exact legacy _ _ _ _ _ ok.read value c use.1 use.2
    | inr c => exact (credit _ _ _ _ _ value c use).1

theorem extend (valid : (MeasuredSanctions.model h terms f r s rows t price n z).admissible a)
    (o : Result K P) (w : Witness (MeasuredSanctions.model h terms f r s rows t price n z) a o) :
    Witness (model h terms f r s rows t price n z) a (o,position rows s.ledger.loss) := by
  obtain ⟨⟨⟨eq,ok,_,_⟩,bound⟩,_⟩ := valid
  subst a
  have path := ((dated_iff ..).mp w).1.1
  apply (joined_iff ..).mpr
  refine ⟨w,?_,rfl,bound,?_⟩
  · exact verified_loss _ _ _ _ _ _ ok _
  · exact (recompute rows price n z s.ledger.loss).trans (congrFun path rows).symm

theorem realizable : JointlyRealizable (model h terms f r s rows t price n z) := by
  intro a valid
  have prior := (same_domain ..).mp valid
  obtain ⟨o,w⟩ := MeasuredSanctions.realizable _ _ _ _ _ _ _ _ _ _ _ prior
  exact ⟨_,extend _ _ _ _ _ _ _ _ _ _ _ prior o w⟩

theorem exact_result (valid : (model h terms f r s rows t price n z).admissible a)
    (o : Result K P) (u : Loss × Nat) :
    Witness (model h terms f r s rows t price n z) a (o,u) ↔
      Witness (MeasuredSanctions.model h terms f r s rows t price n z) a o ∧
        u = position rows s.ledger.loss := by
  have prior := (same_domain ..).mp valid
  constructor
  · intro w
    obtain ⟨old,new,_⟩ := (joined_iff ..).mp w
    have read := ((dated_iff ..).mp new).1.1
    have ok := prior.1.1.2.1
    exact ⟨old,Except.ok.inj (read.symm.trans (position_exact _ _ _ _ _ ok.read (valuation _ _ _ _ _ _ ok)))⟩
  · rintro ⟨w,rfl⟩
    exact extend _ _ _ _ _ _ _ _ _ _ _ prior o w

variable (limits : SanctionDates.Limits)

def Verified : Option Nat → Prop
  | none => ResidualInterest.Outcome h f t price terms r s rows none ∧
    Witness ((apps s rows).dated (fun _ => s.cut) (fun _ => True) (possible s rows))
      (view h s).assessment (position rows s.ledger.loss)
  | some amount => ∃ damage,
    let m := model h terms f r s rows t price amount damage
    let atCut := (view h s).assessment
    m.admissible atCut ∧ ∃ o, Witness m atCut o ∧
      SanctionDates.fits r.observed limits (o.1.journal rows)

theorem verified_iff (ok : Linked h terms f r s rows) (x : Option Nat) :
    Verified h terms f r s rows t price limits x ↔
      MeasuredSanctions.Verified h terms f r s rows t price limits x := by
  cases x with
  | none => exact ⟨And.left,fun w => ⟨w,verified_loss _ _ _ _ _ _ ok _⟩⟩
  | some amount =>
    constructor
    · rintro ⟨d,valid,⟨o,u⟩,w,fit⟩
      exact ⟨d,(same_domain ..).mp valid,o,((exact_result _ _ _ _ _ _ _ _ _ _ _ valid o u).mp w).1,fit⟩
    · rintro ⟨d,valid,o,w,fit⟩
      exact ⟨d,(same_domain ..).mpr valid,_,extend _ _ _ _ _ _ _ _ _ _ _ valid o w,fit⟩

def explains (q : MeasuredSearch.Query) (x : Option Nat) :=
  ∃ snap rs charge, load h terms f q.request = .ok (snap,rs) ∧
    Priced (view h snap) snap.ledger.file t charge ∧
    Verified h terms f q.request snap rs t charge q.limits x

theorem explains_iff (q : MeasuredSearch.Query) (x : Option Nat) :
    explains h terms f t q x ↔ MeasuredSearch.explains h terms f t q x := by
  constructor
  · rintro ⟨snap,rs,charge,read,rate,w⟩
    exact ⟨snap,rs,charge,read,rate,(verified_iff _ _ _ _ _ _ _ _ _ (loaded _ _ _ _ _ _ read) _).mp w⟩
  · rintro ⟨snap,rs,charge,read,rate,w⟩
    exact ⟨snap,rs,charge,read,rate,(verified_iff _ _ _ _ _ _ _ _ _ (loaded _ _ _ _ _ _ read) _).mpr w⟩

theorem review_iff (q : MeasuredSearch.Query) (qs : List MeasuredSearch.Query) (out)
    (ok : MeasuredSearch.review h terms f t (q :: qs) = .ok out) (x : Option Nat) :
    (x,CourtAwardCandidates.Verdict.confirmed) ∈ out ↔
      ∀ u ∈ q :: qs, explains h terms f t u x := by
  simp only [explains_iff,MeasuredSearch.nonempty_iff _ _ _ _ _ _ _ ok]

variable {I : Type} (requests : I → Request) (snap : I → Snapshot K P)
    (journal : I → List (Receipt K P)) (prices : I → DefaultInterest.Priced)

theorem all_dates
    (accepted : ∀ i, load h terms f (requests i) = .ok (snap i,journal i)) (i₀ : I)
    (rated : ∀ i, Priced (view h (snap i)) (snap i).ledger.file t (prices i))
    (free : ∀ i, (requests i).observed = AwardArchive.unrestricted)
    (known : ∀ i, MeasuredSanctions.full (snap i) ∨ ∃ v, MeasuredSanctions.attached (snap i) v) :
    ∃ x, ∀ i, Verified h terms f (requests i) (snap i) (journal i) t (prices i)
      SanctionDates.unrestricted x := by
  obtain ⟨x,all⟩ := MeasuredDates.all_dates _ _ _ _ _ _ _ _ accepted i₀ rated free known
  exact ⟨x,fun i => (verified_iff _ _ _ _ _ _ _ _ _ (loaded _ _ _ _ _ _ (accepted i)) _).mpr (all i)⟩

end Obligations.Audit.LossParagraphs
