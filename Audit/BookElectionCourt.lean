import Audit.BookElection

namespace Obligations.Audit.BookElection
open Consistency Composition ChoiceOfPerformance PerformanceInKind ChoiceSettlement
variable {P : Type} (f : File P)
def original : AlternativeDuty P Act := ⟨f.buyer,f.seller,options f⟩
theorem chosen : Fixes (original f).terms .deadlineMissed .creditorDemands (.fixed (pair f).substitute) :=
  .afterDeadline (Or.inr rfl)

structure Hearing (f : File P) where
  day : Nat
  afterRequest : f.requested ≤ day
  facts : SeveralDebtors.ClaimFacts
  excludes : ExceptionSource → Prop
  asked : Prop
  performance : PerformanceHistory
  ordered : ∀ e, performance = .fulfilled e → f.requested ≤ e.day ∧ e.accepted = true

variable (h : Hearing f)
def hearing : Case P Act :=
  ⟨⟨(original f).fixedDuty (chosen f),f.deadline,h.performance⟩,h.day,h.facts,h.excludes,h.asked⟩

variable (record : CourtRecord (hearing f h)) (day : Nat)
def assessment : Assessment (InKindConsistency.History P Act) Unit :=
  ⟨⟨hearing f h,record⟩,⟨day,0⟩,⟨day,0⟩,()⟩

def stopped := match h.performance with
  | .pending => day
  | .fulfilled e => min day e.day

def accrued := match record with
  | .noInKindOrder | .inKindOnly _ => 0
  | .periodicAward _ _ start _ rate _ => rate * (stopped f h day - start)

def judgment (amount : Nat) :=
  alternativeLaw f (pair f).substitute ∧
  (∀ p, (hearing f h).MayDemandInKind f.seller f.buyer p ↔
    p = (pair f).substitute ∧ (hearing f h).BasisForCoercion) ∧
  ¬ (hearing f h).MayDemandInKind f.seller f.buyer (pair f).main ∧
  Witness (InKindConsistency.court P Act) (assessment f h record day) amount ∧
  amount = record.accrued day

theorem judgment_exact (after : h.day ≤ day) (amount : Nat) :
    judgment f h record day amount ↔ amount = accrued f h record day := by
  have eq : record.accrued day = accrued f h record day := by
    cases record with
    | noInKindOrder | inKindOnly => rfl
    | periodicAward =>
      change _ * h.performance.missedPeriods _ day = _
      cases hist : h.performance <;> simp [accrued,stopped,hist,PerformanceHistory.missedPeriods]
  constructor
  · intro j
    exact j.2.2.2.2.trans eq
  · rintro rfl
    obtain ⟨v,w⟩ := InKindConsistency.court_realizable P Act (assessment f h record day)
      ⟨by simp [assessment,Surety.Moment.before],after⟩
    have read : v = record.accrued day := w.2 .record () _ rfl
    have limit : ∀ p, (hearing f h).MayDemandInKind f.seller f.buyer p ↔
        p = (pair f).substitute ∧ (hearing f h).BasisForCoercion := by
      intro p
      simp [Case.MayDemandInKind,Obligation.MatchesClaim,hearing,AlternativeDuty.fixedDuty,original]
    rw [read,eq] at w
    exact ⟨fixes f _ (Or.inr rfl),limit,fun claim => (pair f).distinct ((limit _).mp claim).1,w,eq.symm⟩

def branches (offer : Offer f) (amount : Nat) :=
  contrast f ∧ judgment f h record day amount ∧
  (FacultativeTiming.MustTakeAt (pair f) f.formed f.deadline offer.allowedLate .pending offer.tender day ↔
    offer.tender.offeredOn ≤ day ∧ offer.allowedLate = true ∧ offer.tender.offered = (pair f).substitute) ∧
  (outstanding f offer day ↔ balance f offer day = f.amount)

theorem branches_exact (offer : Offer f) (after : h.day ≤ day) (amount : Nat) :
    branches f h record day offer amount ↔ amount = accrued f h record day := by
  exact ⟨fun w => (judgment_exact f h record day after amount).mp w.2.1,
    fun eq => ⟨compare f,(judgment_exact f h record day after amount).mpr eq,
      offer_read f offer day (Nat.le_trans h.afterRequest after)⟩⟩

/-- Общая квалификация обеих ветвей одним множеством требований невозможна.
Точное различие между множествами состоит в праве требовать работу. -/
theorem difference (p : Content Act) :
    (FacultativeTiming.MayDemandAfterInaction (pair f) .severalPerformances
      (limit f) (period f) {} f.requested p ∧
     ¬ FacultativeTiming.MayDemandAfterInaction (pair f) .principalWithSubstitute
      (limit f) (period f) {} f.requested p) ↔ p = (pair f).substitute := by
  obtain ⟨single,both,_⟩ := (compare f).2 p
  rw [single,both]
  constructor
  · exact fun h => h.1.resolve_left h.2
  · rintro rfl
    exact ⟨Or.inr rfl,Ne.symm (pair f).distinct⟩

theorem after_completion (event : PerformanceEvent) (done : h.performance = .fulfilled event)
    (visible : event.day ≤ day) (later : Nat) (next : day ≤ later)
    (first second : Nat) (atDay : judgment f h record day first)
    (atLater : judgment f h record later second) : first = second := by
  rw [atDay.2.2.2.2,atLater.2.2.2.2]
  cases record with
  | noInKindOrder | inKindOnly => rfl
  | periodicAward =>
    simp [CourtRecord.accrued,hearing,done,PerformanceHistory.missedPeriods,
      Nat.min_eq_right visible,Nat.min_eq_right (Nat.le_trans visible next)]

end Obligations.Audit.BookElection
