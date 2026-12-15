import Audit.InKindConsistency
import Audit.BookExchange

namespace Obligations.Audit.BookElection
open Consistency Composition ChoiceOfPerformance ChoiceTiming FacultativeTiming PerformanceTerm
open ChoiceSettlement (AlternativeDuty)

inductive Act where
  | pay (amount : Nat)
  | work (specification : String)
  deriving DecidableEq

/-- Две квалификации нового соглашения о положительном остатке.
До даты требования никто не выбирал и не приступал к исполнению. -/
structure File (P : Type) where
  buyer : P
  seller : P
  amount : Nat
  positive : 0 < amount
  work : String
  formed : Nat
  deadline : Nat
  requested : Nat
  ordered : formed ≤ deadline
  missed : deadline < requested

variable {P : Type} (f : File P)
def pair : Facultative (Content Act) :=
  ⟨.perform (.pay f.amount),.perform (.work f.work),by intro h; cases h⟩
def options := asTwoAlternatives (pair f)
def period : Term := .fixed ⟨f.deadline,f.deadline,Nat.le_refl _⟩
def limit : Deadline .debtor := .byPerformanceTerm (period f)
def idle : Assessment (ChoiceConsistency.Inaction Act) Unit :=
  ⟨⟨pair f,period f,{},limit f⟩,⟨f.requested,0⟩,⟨f.requested,0⟩,()⟩

private theorem calendar (d : Nat) : Calendar.lastDay {} d = d := by
  obtain ⟨low,_,early⟩ := Calendar.firstOpenAtOrAfter {} d
  by_cases lt : d < Calendar.lastDay {} d
  · have bad := early d (Nat.le_refl _) lt
    contradiction
  · omega

theorem late : ∃ w, (period f).schedule {} f.requested = .determined w ∧ w.last < f.requested := by
  refine ⟨(Window.mk f.deadline f.deadline (Nat.le_refl _)).extendEnd {},rfl,?_⟩
  change Calendar.lastDay {} f.deadline < f.requested
  rw [calendar]
  exact f.missed

theorem successor : (limit f).phase {} f.requested = .successor := by
  change (if Calendar.lastDay {} f.deadline < f.requested then Phase.successor else .originalHolder) = _
  rw [calendar,if_pos f.missed]

def statement (stage : ChoiceStage (Content Act)) (who : Initiative) (p : Content Act) :
    Assessment (ChoiceConsistency.Declaration (Content Act)) Unit :=
  ⟨⟨options f,stage,who,p⟩,⟨f.requested,0⟩,⟨f.requested,0⟩,()⟩

def alternativeLaw (p : Content Act) :=
  Witness (ChoiceConsistency.alternative (Content Act))
    (statement f .deadlineMissed .creditorDemands p) (some p) ∧
  ∀ who next, Witness (ChoiceConsistency.alternative (Content Act))
    (statement f (.fixed p) who next) (some p) ∧
    ¬ Fixes (options f) (.fixed p) who (.fixed next)

theorem fixes (p : Content Act) (allowed : (options f).available p) :
    alternativeLaw f p := by
  have choice : Fixes (options f) .deadlineMissed .creditorDemands (.fixed p) :=
    .afterDeadline allowed
  obtain ⟨out,w⟩ := ChoiceConsistency.alternative_realizable _
    (statement f .deadlineMissed .creditorDemands p)
    (by simp [ChoiceConsistency.alternative,statement,Surety.Moment.before])
  have same : out = some p := w.2 true () (some p) ⟨choice,rfl⟩
  refine ⟨same ▸ w,?_⟩
  intro who next
  have blocked := (fixedMeansNoFurtherChoice choice who (.fixed next)).1
  obtain ⟨again,v⟩ := ChoiceConsistency.alternative_realizable _
    (statement f (.fixed p) who next)
    (by simp [ChoiceConsistency.alternative,statement,Surety.Moment.before])
  have keep : again = some p := v.2 false () (some p) ⟨blocked,rfl⟩
  exact ⟨keep ▸ v,blocked⟩

def contrast :=
  Witness (ChoiceConsistency.facultative Act) (idle f) (some (pair f).main) ∧
  ∀ p, (MayDemandAfterInaction (pair f) .principalWithSubstitute (limit f) (period f) {} f.requested p ↔
      p = (pair f).main) ∧
    (MayDemandAfterInaction (pair f) .severalPerformances (limit f) (period f) {} f.requested p ↔
      p = (pair f).main ∨ p = (pair f).substitute) ∧
    ((options f).available p → alternativeLaw f p)

theorem compare : contrast f := by
  obtain ⟨o,w⟩ := ChoiceConsistency.facultative_realizable Act (idle f)
    (by simp [ChoiceConsistency.facultative,idle,Surety.Moment.before])
  have eq : o = some (pair f).main := by
    rcases w.1 with h | h
    · exact h.2
    · exact (h.1 (late f)).elim
  refine ⟨eq ▸ w,fun p => ⟨?_,?_,fixes f p⟩⟩
  · exact ⟨fun h => h.2.2,fun h => ⟨late f,rfl,h⟩⟩
  · exact ⟨fun h => ((overdueChoice_iff _ _ _).mp h.2.2).2,
      fun h => ⟨late f,successor f,.afterDeadline h⟩⟩

/-- В факультативной ветви должник предлагает работу после требования.
Зачисление отражается отдельно от предложения. -/
structure Offer (f : File P) where
  allowedLate : Bool
  tender : SubstituteTender (Content Act)
  afterRequest : f.requested ≤ tender.offeredOn

variable (offer : Offer f) (day : Nat)
def replaces := offer.allowedLate && offer.tender.offered == (pair f).substitute &&
  offer.tender.creditedOn.any (fun d => d ≤ day)

def balance := if replaces f offer day then 0 else f.amount

def outstanding :=
  (datedMain f.buyer f.seller (pair f) f.formed f.deadline offer.allowedLate
    .pending offer.tender).DueAndOutstanding day

theorem offer_read (after : f.requested ≤ day) :
    (MustTakeAt (pair f) f.formed f.deadline offer.allowedLate .pending offer.tender day ↔
      offer.tender.offeredOn ≤ day ∧ offer.allowedLate = true ∧ offer.tender.offered = (pair f).substitute) ∧
    (outstanding f offer day ↔ balance f offer day = f.amount) := by
  have started := offer.afterRequest
  have missed := f.missed
  have order := f.ordered
  have formed : f.formed ≤ offer.tender.offeredOn := by omega
  have lateOffer : ¬ offer.tender.offeredOn ≤ f.deadline := by omega
  have mature : f.deadline ≤ day := by omega
  have take : MustTakeAt (pair f) f.formed f.deadline offer.allowedLate .pending offer.tender day ↔
      offer.tender.offeredOn ≤ day ∧ offer.allowedLate = true ∧ offer.tender.offered = (pair f).substitute := by
    rw [mustTakeAt_iff]
    simp [mayTender,formed,lateOffer,and_comm]
    intros; rfl
  refine ⟨take,?_⟩
  unfold outstanding
  rw [substitute_outstanding,take]
  have pos := f.positive
  cases h : offer.tender.creditedOn with
  | none => simp [DatedDuty.DueAndOutstanding,mature,balance,replaces,h,Option.any]
  | some d =>
    have offered := offer.tender.creditAfterOffer d h
    simp [DatedDuty.DueAndOutstanding,mature,balance,replaces,h,Option.any]
    constructor
    · intro no late same visible
      have later := no (Nat.le_trans offered visible) late same
      omega
    · intro no _ late same
      by_cases visible : d ≤ day
      · have falseEq := no late same visible
        omega
      · omega

end Obligations.Audit.BookElection
