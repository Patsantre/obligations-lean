import Audit.BookCashSale

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {K P I B L Q R : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency
variable (a z : Position) (days : Series)
open FundedSeries FundedSearch ThirdPartyCalendar
open ClaimTransfer.Bargain NoticeDiagnosis
open ReceiptCalendar (Demand)
variable {D : Type} [DecidableEq D] (r : Register D K P)
variable (ev : List (Attribution K P)) (qs : List (Observation P)) (ds : List Demand)
open ClaimTransfer
open ClaimTransfer.Formality
variable (c : Sale K P)

def broken := c.ban && !(resale g p a r c).proposal.consented

def admission (breach : Bool) :=
  Witness CessionAdmissionConsistency.model (banCase g p a r c)
    ((.passed,2,(soldClaim g p a r).quantity,0),breach)

theorem admission_exact (pos : 0 < (soldClaim g p a r).quantity) (breach : Bool) :
    admission g p a r c breach ↔ broken g p a r c = breach := by
  obtain ⟨o,w⟩ := CessionAdmissionConsistency.cession_realizable (banCase g p a r c) trivial
  have title : o.1 = (.passed,2,(soldClaim g p a r).quantity,0) := by
    rw [w.1.1]
    simp [banCase,Nat.sub_add_cancel pos]
  have eq : o.2 = broken g p a r c := by
    apply Bool.eq_iff_iff.mpr
    simpa [banCase,broken] using w.1.2
  constructor
  · intro v
    apply Bool.eq_iff_iff.mpr
    simpa [banCase,broken] using v.1.2.symm
  · rintro rfl
    unfold admission
    rw [← title,← eq]
    exact w

def form (effect : Effect) :=
  ∃ doc, Witness CessionRegistrationConsistency.model (regCase g p a r c) (.ok doc,effect) ∧
    doc.proposal = (resale g p a r c).proposal ∧
    ∃ b, doc.onTransfer = .ok b ∧ b.finding = .passed ∧ b.holder = c.buyer ∧
      b.holderBalance = (soldClaim g p a r).quantity ∧ b.discharged = 0

def document := c.facts.fileThrough c.reliance.contract (saleFile g p a r c)
  c.reliance.acquired r.through

def result := c.facts.effectOn (saleFile g p a r c) c.reliance r.through

def reviewForm : Bool :=
  match document g p a r c with
  | .error _ => false
  | .ok doc =>
    match doc.onTransfer with
    | .error _ => false
    | .ok b => decide (doc.proposal = (resale g p a r c).proposal ∧
        b.finding = .passed ∧ b.holder = c.buyer ∧
        b.holderBalance = (soldClaim g p a r).quantity ∧ b.discharged = 0)

theorem form_exact (valid : scope g p a r c) (effect : Effect) :
    form g p a r c effect ↔ reviewForm g p a r c = true ∧ result g p a r c = .ok effect := by
  have eq (x) (w : Witness CessionRegistrationConsistency.model (regCase g p a r c) x) :
      document g p a r c = x.1 ∧ result g p a r c = .ok x.2 :=
    ⟨w.1.1.symm,w.2 [] () (.purchaser _) rfl⟩
  constructor
  · rintro ⟨doc,w,same,b,read,facts⟩
    obtain ⟨d,e⟩ := eq _ w
    refine ⟨?_,e⟩
    simp [reviewForm,d,read,same,facts]
  · rintro ⟨checked,e⟩
    obtain ⟨⟨raw,out⟩,w⟩ := CessionRegistrationConsistency.registration_realizable
      (regCase g p a r c) valid.2.2.2.2.2.2
    obtain ⟨d,known⟩ := eq _ w
    have same : out = effect := Except.ok.inj (known.symm.trans e)
    subst out
    change document g p a r c = raw at d
    unfold reviewForm at checked
    rw [d] at checked
    cases raw with
    | error => contradiction
    | ok doc =>
      cases read : doc.onTransfer with
      | error => simp [read] at checked
      | ok b =>
        simp only [read,decide_eq_true_eq] at checked
        exact ⟨doc,w,checked.1,b,read,checked.2⟩

end Obligations.Audit.BookCash
