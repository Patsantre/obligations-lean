import Audit.BookFillTitle
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)

variable (b : Nat) (d : Surety.Distribution)
variable (m : Resale Id Party) (onDay : Nat) (cut : Moment) (r : Profile)
open ClaimTransfer
variable (g : DealFacts Id Party) (acct : Collection Id Party d)

theorem title_valid (ok : TitleOK p d m cut g acct) :
    FutureAssignmentConsistency.model.admissible (stageAt p d m onDay cut g) ∧
    (AssignmentTurnoverConsistency.model Id Party Unit Unit d.remaining.surety).admissible
      (turnoverAt p d m cut g acct) := by
  refine ⟨⟨ok.complete,?_,?_,rfl,?_,rfl,rfl,rfl⟩,?_⟩
  · simp [stageAt,Moment.before]
  · simp [stageAt,Moment.before]
  · simp [stageAt,Future.Description.covers,Option.any]
  intro id lot _
  exact ⟨rfl,fun _ e => by cases e⟩

def breach := g.ban && !(titleFile p d m cut g).proposal.consented

theorem ban_result (deal : ResaleOK p d m onDay cut)
    {o} (w : Witness CessionAdmissionConsistency.model (admissionAt p d m cut g) o) :
    o.1 = (.passed,2,(assignedValue d m).holderLeft,0) ∧ o.2 = breach p d m cut g := by
  have pos : 0 < (assignedValue d m).holderLeft := Nat.lt_min.mpr ⟨deal.portion,deal.positive⟩
  constructor
  · rw [w.1.1]
    simp [admissionAt,Nat.sub_add_cancel pos]
  apply Bool.eq_iff_iff.mpr
  simpa [breach,admissionAt] using w.1.2

def stageValue : Future.Stage :=
  let f := (stageAt p d m onDay cut g).history
  .identified (f.right.kind g.form.agreed) m.effective

theorem stage_result (ok : TitleOK p d m cut g acct)
    {o} (w : Witness FutureAssignmentConsistency.model (stageAt p d m onDay cut g) o) :
    o = stageValue p d m onDay cut g := by
  apply (w.1.2 m.effective).mpr
  have self : m.effective.before m.effective = false := by simp [Moment.before]
  have later : m.effective.before (whenPaid p) = false := by
    have := ok.earlier
    simp [Moment.before] at this ⊢
    omega
  refine ⟨⟨later,ok.signed,?_⟩,?_⟩
  · intro t h
    change some m.effective = some t at h
    exact (Option.some.inj h) ▸ self
  change m.effective = Future.later (whenPaid p) (Future.later g.form.agreed m.effective)
  have time : Future.later g.form.agreed m.effective = m.effective := by
    unfold Future.later
    split
    · rfl
    rename_i h
    have le := ok.signed
    cases ea : g.form.agreed
    cases eb : m.effective
    simp [ea,eb,Moment.before] at h le
    congr 1 <;> omega
  rw [time]
  simp [Future.later,ok.earlier]

def effectValue := g.form.effectOn (titleFile p d m cut g) g.third cut
def turnoverValue := Bargain.turnover acct (titleFile p d m cut g) [] cut
def riskValue :=
  let h := (riskAt p d m cut g).history
  (Priority.Order.mk (some h.first) h.laterGrants).paymentRisk h.right h.assignor h.payment
    g.paidOn h.facts cut cut

theorem turnover_result (ok : TitleOK p d m cut g acct)
    {o} (w : Witness (AssignmentTurnoverConsistency.model Id Party Unit Unit d.remaining.surety)
      (turnoverAt p d m cut g acct) o) : turnoverValue p d m cut g acct = .ok o.2.2 := by
  rw [w.1.2.2.1]
  exact AssignmentTurnoverConsistency.turnover_result _ _ (title_valid p d m 0 cut g acct ok).2

theorem risk_result {o} (w : Witness (AssignmentRiskConsistency.model Id Party Unit)
    (riskAt p d m cut g) o) : riskValue p d m cut g = .ok (some o) :=
  w.2 () () (.report _) rfl

end Obligations.Audit.BookFill
